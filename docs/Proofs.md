# Guide to the formalization

[Paper](../paper/Logarithmic-Effective-Depth.pdf) · [Repository overview](../README.md) · [Statement inspector](../scripts/Statements.lean)

The manuscript numbers its main results 1–5. Below, **proved** means a Lean theorem for the objects described. **Required** identifies the missing mathematical connection to the circuit ensemble. All gate laws in the formalization are finite. A continuous ensemble, including Haar-random gates, would require a further argument.

## An example you can check end to end

[`Product.restart`](../NoisyRCS/Product.lean#L258) proves a special case without entangling gates. Each site starts in an arbitrary one-qubit state. At each step and site, independently choose one of [twelve rotations](../NoisyRCS/Qubit.lean), then apply amplitude damping with $0<\gamma\le 1$. Compare the final computational-basis distributions of the full circuit and of its last $m$ layers restarted from the maximally mixed product state. For any number of discarded layers, the total variation error exceeds $\varepsilon$ with probability at most $\delta$ if

$$
m\;\ge\;\frac{3}{4\gamma-\gamma^2}\log\frac{3n^2}{\delta\varepsilon^2}.
$$

[`Qubit.rotation_isotropic`](../NoisyRCS/Qubit.lean#L175) verifies the moment condition by finite calculation. [`Qubit.avg_sq_distance`](../NoisyRCS/Qubit.lean#L95) proves the exact contraction of squared Bloch separation. [`Qubit.avg_traceNorm`](../NoisyRCS/Qubit.lean#L309) connects this to the matrix trace norm. [`Product.uniform_cutoff`](../NoisyRCS/Product.lean#L184) gives one event on which the guarantee holds for every pair of product inputs. This example does not address the entangling gates in the general theorem.

## 1. Fixed-input trace distance

For a fixed pair of inputs, average over the gates **before** taking the supremum. [`Trace.effective_depth`](../NoisyRCS/Trace.lean#L146) proves both inequalities in Eq. (1) from [`Trace.Data`](../NoisyRCS/Trace.lean#L45). The bound is

$$
2e^{p/8}\sqrt{n\log 2}\,e^{-pm/(16b)}.
$$

Here $p$ is one minus the unitarity, $b$ is the site coverage interval and $m$ counts retained layers. The prefix and suffix have separate laws. The prefix may change the state entering the suffix. It cannot depend on the sampled suffix. [`Trace.fixed_pair`](../NoisyRCS/Trace.lean#L109) includes $m<b$, and [`Trace.exponent`](../NoisyRCS/Trace.lean#L97) handles the floor in the number of complete blocks.

| Step | What Lean proves |
|---|---|
| Probability and states | [`avg_sq`](../NoisyRCS/Probability.lean#L55) bounds the squared mean. [`tv_le_td`](../NoisyRCS/States.lean#L60) controls a finite measurement. [`td_eq_traceNorm`](../NoisyRCS/Norm.lean#L253) derives the factor of one half from the positive spectral projector. |
| Relative entropy | [`Pinsker.relative`](../NoisyRCS/Overlap.lean#L54) uses the two eigenbases and natural logarithms. A support proof excludes infinite entropy. [`Scalar.entropy_lower`](../NoisyRCS/Scalar.lean#L88), [`Witness.witness`](../NoisyRCS/Witness.lean#L104) and [`Pinsker.quantum`](../NoisyRCS/Pinsker.lean#L51) prove the quantum Pinsker inequality for these states. |
| Noise | [`Noise.strength_zero_iff_unitary`](../NoisyRCS/Noise.lean#L457) uses preservation of the Bloch ball and positivity of the Choi matrix. [`Noise.kappa_single`](../NoisyRCS/Noise.lean#L265) and [`Noise.kappa_pair`](../NoisyRCS/Noise.lean#L272) bound the coefficients for powers of the noise. |
| Random gates | [`Twirl.normal_with_reference`](../NoisyRCS/Twirl.lean#L304) computes the twirl from two moment identities in transfer coordinates. [`Entropy.diagonal_mixture`](../NoisyRCS/Entropy.lean#L347) proves the mixture estimate for strictly positive classical distributions. [`Entropy.gate_contraction`](../NoisyRCS/Entropy.lean#L298) handles a regularized segment given the operator and entropy inequalities in its hypotheses. |
| Coverage | [`Entropy.cover`](../NoisyRCS/Entropy.lean#L496) telescopes local deficits. [`Trace.Block`](../NoisyRCS/Trace.lean#L20) records the local loss and the bound on untouched sites. [`Trace.information`](../NoisyRCS/Trace.lean#L56) iterates over blocks. [`Checks.resetData`](../NoisyRCS/Checks.lean#L57) and [`Checks.identity_excluded`](../NoisyRCS/Checks.lean#L67) test the assumptions on replacement and identity maps. |

**Required.** Construct [`Trace.Data`](../NoisyRCS/Trace.lean#L45) from the actual schedule, independent unitary designs and noise. This includes proving the transfer moments, quantum data processing and the matrix logarithm estimates used in the one-gate argument, controlling the regularized limit, deriving the local inequalities for the reversed Choi process, and proving the common-center preparation estimate. The scalar variables in a block are not yet constructed from a circuit.

## 2. Classical simulation in one dimension

[`Trace.after_cutoff`](../NoisyRCS/Trace.lean#L161) proves the ceiling in Eq. (3) suffices. [`Simulation.long`](../NoisyRCS/Simulation.lean#L49) combines the trace estimate with a numerical error budget of $\varepsilon/2$. Only the suffix is available to the estimator. [`Simulation.short`](../NoisyRCS/Simulation.lean#L38) treats the case where the circuit is kept intact. The bound is over gate draws. The distribution of the classical algorithm already averages over its random bits.

- [`Sampling.seeded_error`](../NoisyRCS/Sampling.lean#L552) proves the actual output frequencies from uniform integer seeds, including clipping signed estimates and handling prefixes of zero mass.
- [`Chain.child_exact`](../NoisyRCS/Chain.lean#L193) and [`Chain.ring_exact`](../NoisyRCS/Chain.lean#L213) prove the prefix-sum identities for supplied site tensors. [`Chain.chain_cost`](../NoisyRCS/Chain.lean#L309), [`Chain.ring_cost`](../NoisyRCS/Chain.lean#L321) and [`Chain.polynomial`](../NoisyRCS/Chain.lean#L461) bound the corresponding arithmetic counts.

**Required.** Derive the site tensors from the channel and product input, relate their contractions to the Born probabilities, and construct [`Simulation.Table`](../NoisyRCS/Simulation.lean#L20) at the stated precision and bit cost. The table is a mathematical function over prefixes. The Lean proof does not propose enumerating all prefixes.

## 3. Uniform approximation with a reference

The order of quantifiers changes. The restart state and the joint input can depend on the gates. [`Reference.replace_ref`](../NoisyRCS/Reference.lean#L209) computes the action on a reference and [`Reference.induced_eq`](../NoisyRCS/Reference.lean#L387) relates a Hermitian signed-input quantity to the operational distance over all finite reference systems. [`Reference.uniform_tail`](../NoisyRCS/Reference.lean#L579) gives one good event for all inputs.

[`Diamond.first_stop_iff`](../NoisyRCS/Diamond.lean#L276) identifies the choices fixed at the stopping radius. [`Diamond.connected_count`](../NoisyRCS/Diamond.lean#L576) counts possible components. [`Diamond.site_window`](../NoisyRCS/Diamond.lean#L667) sums their costs conditional on graph and row estimates. [`Uniform.all_depths`](../NoisyRCS/Uniform.lean#L30) uses [`Uniform.Windows`](../NoisyRCS/Uniform.lean#L19) to obtain an exponential bound at all depths, with the factor of two for the unhalved distance. [`Uniform.site_exponent`](../NoisyRCS/Uniform.lean#L47) derives the power $p^{D+1}$ from two scale estimates.

**Required.** Construct the stopped expansion for each window and establish the geometric, boundary and second-moment hypotheses. The equality to the full complex induced diamond norm and the reference-dimension cutoff remain open in this formalization. The sharper edge-coverage rate is also open.

## 4. Weak noise in higher dimensions

[`Lattice.det_recursion`](../NoisyRCS/Lattice.lean#L95) and [`Lattice.root_error`](../NoisyRCS/Lattice.lean#L150) control the fitted probability without dividing by the fitted denominators. [`Lattice.exists_minimizer`](../NoisyRCS/Lattice.lean#L209) proves existence for a finite tree. [`Lattice.sampling_criterion`](../NoisyRCS/Lattice.lean#L526) gives the probability guarantee under the path, parity, fit and envelope assumptions. [`Lattice.square_cover`](../NoisyRCS/Lattice.lean#L436) and [`Lattice.square_criterion`](../NoisyRCS/Lattice.lean#L451) check numerical inequalities used at the end of the square-lattice argument.

**Required.** Prove the circuit expansion, its path counts, moment and envelope bounds, and the algorithmic cost. The numerical inequalities alone do not prove the stated damping thresholds or minimum-depth conditions.

## 5. Necessity of logarithmic depth

[`Lower.pack`](../NoisyRCS/Lower.lean#L496) selects disjoint cones given conflict bounds. [`Lower.distinguish`](../NoisyRCS/Lower.lean#L166) amplifies a local signal. [`Lower.predict_full`](../NoisyRCS/Lower.lean#L450) handles predictions based on the visible suffix, allowing correlations between predicted bits. [`Lower.arbitrary_tends_to_one`](../NoisyRCS/Lower.lean#L540), [`Lower.lattice_tends_to_one`](../NoisyRCS/Lower.lean#L632) and [`Lower.idle_tends_to_one`](../NoisyRCS/Lower.lean#L558) establish asymptotic implications from the corresponding deficit bounds.

**Required.** Derive the product marginals, covariance, measurement-basis averages and hidden-layer variance from the quantum circuit. The lower bound concerns predictors that discard gates. It does not rule out algorithms with access to the full circuit.

## Reproducing the audit

Run [the verification script](../scripts/verify.sh) and then `lake env lean scripts/Statements.lean`. The latter prints the key types and the definitions of the outstanding hypotheses. The [axiom audit](../scripts/Audit.lean) visits the transitive dependencies of every declaration in the imported project modules. It detects undeclared proof dependencies such as placeholders. It cannot determine whether a hypothesis follows from a physical model.
