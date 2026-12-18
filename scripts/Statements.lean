import NoisyRCS

/-! Inspect the hypotheses of key results with
    lake env lean scripts/Statements.lean
-/

open NoisyRCS

-- Distance, entropy and qubit noise.
#check td_eq_traceNorm
#print Pinsker.Supported
#print Pinsker.relative
#check Pinsker.quantum
#check Noise.strength_zero_iff_unitary
#check Noise.kappa_single
#check Noise.kappa_pair
#check Twirl.normal_with_reference
#check Entropy.gate_contraction

-- A concrete ensemble.
#check Qubit.damping_logarithmic
#check Product.logarithmic_depth
#check Product.restart

-- The two inequalities of Theorem 1 and the sampling reduction.
#print Trace.Block
#print Trace.Data
#check Trace.effective_depth
#check Checks.resetData
#check Checks.identity_excluded
#print Simulation.Table
#check Simulation.short
#check Simulation.long
#check Sampling.seeded_error
#check Chain.chain_cost
#check Chain.ring_cost
#check Chain.polynomial

-- Theorems 3–5.
#print Reference.dist
#print Reference.restart
#check Reference.induced_eq
#check Diamond.site_window
#print Uniform.Windows
#check Uniform.all_depths
#check Uniform.site_exponent
#check Lattice.sampling_criterion
#check Lattice.square_criterion
#check Lower.distinguish
#check Lower.predict_full
#check Lower.arbitrary_tends_to_one
#check Lower.idle_tends_to_one
