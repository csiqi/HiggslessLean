import Torus

-- Run with lake env lean Audit.lean after building Torus.
#print axioms Torus.Action.max_stabilizer
#print axioms Torus.Action.zero_of_test
#print axioms Torus.Action.test_of_zero
#print axioms Torus.Action.higgsless_iff
#print axioms Torus.Action.higgsless_iff_flats
#print axioms Torus.Action.max_zero_iff
#print axioms Torus.Action.close_weights
#print axioms Torus.Action.finite_flats
#print axioms Torus.Action.torus_quotient_iff
#print axioms Torus.safe_I
#print axioms Torus.safe_II
#print axioms Torus.E.safe
#print axioms Torus.D.safe
#print axioms Torus.VI.safe_VI
#print axioms Torus.VI.safe_raw
#print axioms Torus.table2_bound
#print axioms Torus.restricted_bound
#print axioms Torus.Action.table2_test
#print axioms Torus.Action.table2_higgsless
#print axioms Torus.Action.table2_max_zero
#print axioms Torus.Action.table2_point
#print axioms Torus.Checks.rowI
#print axioms Torus.Checks.rowII
#print axioms Torus.Checks.rowIII
#print axioms Torus.Checks.rowIV
#print axioms Torus.Checks.rowV
#print axioms Torus.Checks.rowVI

-- The explicit theory (vi). Display the hypotheses as well as the kernel axioms.
open scoped Matrix.Norms.Frobenius
open Torus.VI
#check only_vacuum
#check fields_vanish
#check ComponentsForm.draft_vacuum
#check one_point
#check origin_mem_closure
#check invariant_eq_origin
#check sample_unstable
#print Torus.VI.DTerms
#print Torus.VI.FTerms
#print Torus.VI.ComponentsForm.complexEquations
#print axioms Torus.Action.move_into
#print axioms Torus.VI.group_finrank
#print axioms Torus.VI.usp8_finrank
#print axioms Torus.VI.so6_finrank
#print axioms Torus.VI.cartan_finrank
#print axioms Torus.VI.matter_finrank
#print axioms Torus.VI.contract_trace
#print axioms Torus.VI.gaugeCentral_dim
#print axioms Torus.VI.product_central_freq
#print axioms Torus.VI.model_fixed_exact
#print axioms Torus.VI.character_bound
#print axioms Torus.VI.model_test
#print axioms Torus.VI.higgsless
#print axioms Torus.VI.fterms_iff
#print axioms Torus.VI.flat_iff
#print axioms Torus.VI.only_vacuum
#print axioms Torus.VI.fields_vanish
#print axioms Torus.VI.ComponentsForm.paired_hermitian
#print axioms Torus.VI.ComponentsForm.draft_vacuum
#print axioms Torus.VI.one_point
#print axioms Torus.VI.origin_mem_closure
#print axioms Torus.VI.invariant_eq_origin
#print axioms Torus.VI.sample_unstable

-- Paper I. Expose the six actions as well as the quantifiers.
#print Torus.PaperI.InRow
#print Torus.Action.Higgsless
#print Torus.Action.ZeroMoment
#print Torus.Action.holZero
#check Torus.PaperI.all_higgsless
#check Torus.PaperI.only_vacuum
#check Torus.PaperI.one_point
#check Torus.PaperI.closure
#check Torus.PaperI.no_witness
#check Torus.PaperI.invariant_nilpotent
#print axioms Torus.PaperI.all_higgsless
#print axioms Torus.PaperI.only_vacuum
#print axioms Torus.PaperI.one_point
#print axioms Torus.PaperI.closure
#print axioms Torus.PaperI.no_witness
#print axioms Torus.PaperI.invariant_nilpotent

-- The two smaller tensor representations.
#check Torus.First.flat_vacuum
#check Torus.First.field_vanishes
#check Torus.First.traceless_iff
#print Torus.First.moment
#check Torus.First.first_contraction_insufficient
#check Torus.First.first_contraction_unnecessary
#print axioms Torus.First.matter_complex_finrank
#print axioms Torus.First.group_finrank
#print axioms Torus.First.traceless_iff
#print axioms Torus.First.moment_expansion
#print axioms Torus.First.fterms_iff
#print axioms Torus.First.first_contraction_insufficient
#print axioms Torus.First.first_contraction_unnecessary
#print axioms Torus.First.neutral_dim
#print axioms Torus.First.character_bound
#print axioms Torus.First.higgsless
#print axioms Torus.First.flat_vacuum
#check Torus.Second.fields_vanish
#print axioms Torus.Second.gauge_finrank
#print axioms Torus.Second.matter_finrank
#print axioms Torus.Second.cartan_finrank
#print axioms Torus.Second.higgsless
#print axioms Torus.Second.fields_vanish

-- Quivers, with ranks and the number of vertices left unbounded.
#print Torus.Graph.Diagram.BoundedGood
#check Torus.Graph.Diagram.criterion
#check Torus.Graph.Diagram.check_false_iff
#check Torus.Graph.e7_higgsless
#check Torus.Graph.e8_higgsless
#check Torus.Graph.evenD_higgsless
#check Torus.Graph.evenD_dimensions
#print axioms Torus.Graph.Diagram.criterion
#print axioms Torus.Graph.Diagram.check_iff
#print axioms Torus.Graph.Diagram.check_false_iff
#print axioms Torus.Graph.Diagram.balanced_unique
#print axioms Torus.Graph.e7_balanced
#print axioms Torus.Graph.e8_balanced
#print axioms Torus.Graph.evenD_balanced
#print axioms Torus.Graph.e7_dimensions
#print axioms Torus.Graph.e8_dimensions
#print axioms Torus.Graph.evenD_dimensions
#print axioms Torus.Graph.e7_higgsless
#print axioms Torus.Graph.e8_higgsless
#print axioms Torus.Graph.evenD_higgsless
#print axioms Torus.Graph.Diagram.finiteADE_higgsless
#print axioms Torus.Graph.path_higgsless
#print axioms Torus.Graph.fork_higgsless
#print axioms Torus.Graph.e6_higgsless
#print axioms Torus.Graph.e7_arbitrary
#print axioms Torus.Graph.e8_arbitrary
#print axioms Torus.Graph.Diagram.marked_vacuum
#print axioms Torus.Graph.Diagram.dense_vacuum
#print axioms Torus.Graph.Diagram.star_vacuum
#print axioms Torus.Graph.Diagram.fork_vacuum
#print axioms Torus.Graph.Diagram.affineA_vacuum
#print axioms Torus.Graph.Diagram.affineD_vacuum
#print axioms Torus.Graph.Diagram.affineE6_vacuum
#print axioms Torus.Graph.Diagram.affineE7_vacuum
#print axioms Torus.Graph.Diagram.affineE8_vacuum

-- What it means for an invariant to vanish, including before reduction.
#check Torus.Action.Subtheory.extend_nonzero
#print Torus.Action.Coordinates.HasWitness
#check Torus.Action.Presentation.zeros
#check Torus.Action.Presentation.nilpotent
#print axioms Torus.Action.Subtheory.extend_nonzero
#print axioms Torus.Action.higgsless_of_subalgebra
#print axioms Torus.Action.origin_closure
#print axioms Torus.Action.infinitesimal_constant
#print axioms Torus.Action.Coordinates.derivative
#print axioms Torus.NaturalFunction.evaluation
#print axioms Torus.Action.Coordinates.natural_vanish
#print axioms Torus.Action.Coordinates.no_witness
#print axioms Torus.Action.presentation
#print axioms Torus.Action.Presentation.zeros
#print axioms Torus.Action.Presentation.nilpotent
#check Torus.PaperI.no_gaussian_witness
#print axioms Torus.PaperI.no_gaussian_witness

-- The exhaustive part for balanced trivalent stars.
#print Torus.Graph.Ray
#print Torus.Graph.Tripod.Listed
#check Torus.Graph.Tripod.classification
#check Torus.Graph.Tripod.off_list
#print axioms Torus.Graph.Ray.no_leaf
#print axioms Torus.Graph.Ray.no_chain
#print axioms Torus.Graph.Ray.profiles
#print axioms Torus.Graph.Tripod.classification
#print axioms Torus.Graph.Tripod.off_list

-- We derive the fork and the three arms from an arbitrary connected diagram.
#print Torus.Graph.Diagram.Connected
#print Torus.Graph.Diagram.Balanced
#print Torus.Graph.Diagram.Isomorphic
#print Torus.Graph.Diagram.InPaper
#check Torus.Graph.Diagram.classification
#check Torus.Graph.Diagram.off_list
#print axioms Torus.Graph.Diagram.fork_decrease
#print axioms Torus.Graph.Diagram.branch
#print axioms Torus.Graph.Diagram.center
#print axioms Torus.Graph.Diagram.reduce_to_star
#print axioms Torus.Graph.Tripod.matchE
#print axioms Torus.Graph.Tripod.matchD
#print axioms Torus.Graph.Diagram.classification
#print axioms Torus.Graph.Diagram.off_list
#print Torus.Graph.Diagram.HasAffine
#check Torus.Graph.Diagram.affine_vacuum
#print axioms Torus.Graph.Diagram.affine_vacuum
