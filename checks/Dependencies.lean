import MajdaGradientBlowup
import Lean

/-! Follow type and proof terms of project declarations in the loaded kernel environment.
Library implementation nodes outside MajdaGradientBlowup are excluded. Positive controls ensure
the traversal actually sees proof bodies. This is supplementary to the independent audit. -/

open Lean Elab Command

private def isProject (n : Name) : Bool :=
  n.toString.contains "MajdaGradientBlowup"

private partial def projectClosure (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || !isProject n then projectClosure env rest seen else
    let children := match env.checked.get.find? n with
      | some ci => ci.getUsedConstantsAsSet.toList
      | none => []
    projectClosure env (children ++ rest) (seen.insert n)

elab "#check_path " root:ident " contains " hit:ident : command => do
  let s := projectClosure (← getEnv) [root.getId]
  unless s.contains hit.getId do throwError "Missing required proof dependency {hit.getId} in {root.getId}"
  logInfo m!"PRESENT {root.getId} -> {hit.getId}"

elab "#check_path " root:ident " excludes " hit:ident : command => do
  let s := projectClosure (← getEnv) [root.getId]
  if s.contains hit.getId then throwError "Unexpected proof dependency {hit.getId} in {root.getId}"
  logInfo m!"ABSENT {root.getId} -> {hit.getId}"

#check_path MajdaGradientBlowup.Proofs.PaperRoute.theorem31_from_local contains MajdaGradientBlowup.Proofs.PaperRoute.past_window
#check_path MajdaGradientBlowup.Proofs.PaperRoute.theorem31_from_local contains MajdaGradientBlowup.Proofs.SobolevContinuation.cannot_stop_by_S
#check_path MajdaGradientBlowup.Proofs.PaperRoute.theorem31_from_local contains MajdaGradientBlowup.Proofs.PaperRoute.bootstrapWindow
#check_path MajdaGradientBlowup.Proofs.PaperRoute.theorem31_from_local excludes MajdaGradientBlowup.Drivers.exists_cutEvolution
#check_path MajdaGradientBlowup.Proofs.PaperRoute.theorem31_from_local excludes MajdaGradientBlowup.PaperFrozen.concrete_solution


#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Proofs.PaperRoute.past_window
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Proofs.OriginalBootstrap.packet_tracking
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Proofs.OriginalBootstrap.input_running
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Proofs.IntegratingFactor.R63
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Proofs.IntegratingFactor.weighted_source
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.PacketInitial.physical_initial
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Compatibility.augmented_of_physical
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Resonance.residual_identity
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local excludes MajdaGradientBlowup.Tracking.tracking_bounds
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local excludes MajdaGradientBlowup.Drivers.exists_cutEvolution
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local excludes MajdaGradientBlowup.FinalConstruction.exact_singlePackets_of_envelopes
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.PaperCompact.exact_gradient_identity
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Scales.centerLower_monotone_and_sup
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Proofs.PaperRoute.OriginalSupport.support_of_physical
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Proofs.PaperRoute.OriginalSupport.R73
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Proofs.PaperRoute.OriginalSupport.duhamel
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.Proofs.PaperRoute.zero_of_integral_gronwall
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local excludes MajdaGradientBlowup.Cone.gradient_zero_outside
#check_path MajdaGradientBlowup.Proofs.gradient_estimate_false_from_local contains MajdaGradientBlowup.Proofs.ConeEnergy.lemma25
#check_path MajdaGradientBlowup.Proofs.gradient_estimate_false_from_local contains MajdaGradientBlowup.Proofs.compactMaximumForEstimate
#check_path MajdaGradientBlowup.Proofs.gradient_estimate_false_from_local excludes MajdaGradientBlowup.Drivers.exists_cutEvolution
#check_path MajdaGradientBlowup.Proofs.PaperRoute.invoke_quoted69 contains MajdaGradientBlowup.Proofs.PaperRoute.quoted69_hypotheses
#check_path MajdaGradientBlowup.Proofs.PaperRoute.invoke_quoted69 excludes MajdaGradientBlowup.Drivers.exists_cutEvolution
#check_path MajdaGradientBlowup.Proofs.PaperRoute.higher_level_reaches_window contains MajdaGradientBlowup.Proofs.PaperRoute.lower_order_on
#check_path MajdaGradientBlowup.Proofs.PaperRoute.higher_level_reaches_window excludes MajdaGradientBlowup.Proofs.ConeEnergy.physical_unique
#check_path MajdaGradientBlowup.Proofs.PaperRoute.selected_smooth_of_higher_local contains MajdaGradientBlowup.Proofs.PaperRoute.higher_level_reaches_window
#check_path MajdaGradientBlowup.Proofs.Higher.smooth_gluing contains MajdaGradientBlowup.TracedCones.relative_sum_cases
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_local contains MajdaGradientBlowup.TracedCones.relative_sum_cases
#check_path MajdaGradientBlowup.Proofs.PaperRoute.sp1_finite_from_quote contains MajdaGradientBlowup.Proofs.PaperRoute.contained_continuation_from_quote
#check_path MajdaGradientBlowup.Proofs.PaperRoute.sp1_finite_from_quote contains MajdaGradientBlowup.Proofs.SobolevContinuation.uniform_of_energy_ineq
#check_path MajdaGradientBlowup.Proofs.PaperRoute.packet_SP1_to_SP7 contains MajdaGradientBlowup.Proofs.PaperRoute.errorRate_at_threshold
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.theorem69_from_standard_results
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.short_time_in_compact
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.continuation_by_restart
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.compact_quadratic_bounds
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.energy_comparison_of_bounds
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.energy_inequality_from_tools
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.energy_identity_on_slab
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.regularized_sobolev_jet
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.difference_kernel_bound_from_young
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.compact_symmetrizer_bounds
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.tame_forcing_on_lifetime
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.SobolevMollifier.energy_identity_by_mollification
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.invoke_quoted69
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.localInput_from_quoted69
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.energy_bounds_from_quote
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.OriginalSupport.R73
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.packedFromLocal
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations contains MajdaGradientBlowup.TracedCones.relative_sum_cases
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations excludes MajdaGradientBlowup.Drivers.exists_cutEvolution
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations excludes MajdaGradientBlowup.Cone.gradient_zero_outside
#check_path MajdaGradientBlowup.Proofs.printed_theorem31_from_citations excludes MajdaGradientBlowup.FinalConstruction.exact_singlePackets_of_envelopes
#check_path MajdaGradientBlowup.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.packedFromLocal
#check_path MajdaGradientBlowup.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.higher_level_reaches_window
#check_path MajdaGradientBlowup.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.h3_uniqueness_for_packet
#check_path MajdaGradientBlowup.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaGradientBlowup.Proofs.ConeEnergy.physical_unique_via_lemma25
#check_path MajdaGradientBlowup.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.joint_smooth_from_spatial_time
#check_path MajdaGradientBlowup.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaGradientBlowup.Proofs.Higher.smooth_gluing
#check_path MajdaGradientBlowup.Proofs.PaperRoute.packed_regularities_from_citations excludes MajdaGradientBlowup.Proofs.PaperRoute.second_of_selected_local_packets
#check_path MajdaGradientBlowup.Proofs.gradient_estimate_false_from_citations contains MajdaGradientBlowup.Proofs.PaperRoute.assemblyPacket
