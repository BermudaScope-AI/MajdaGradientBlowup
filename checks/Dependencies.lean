import V10
import Lean

/-! Follow type and proof terms of project declarations in the loaded kernel environment.
Library implementation nodes outside MajdaLi/V10 are excluded. Positive controls ensure
the traversal actually sees proof bodies. This is supplementary to the independent audit. -/

open Lean Elab Command

private def isProject (n : Name) : Bool :=
  n.toString.contains "MajdaLi" || n.toString.contains "V10"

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

#check_path V10.PaperRoute.theorem31_from_local contains V10.PaperRoute.past_window
#check_path V10.PaperRoute.theorem31_from_local contains V10.SobolevContinuation.cannot_stop_by_S
#check_path V10.PaperRoute.theorem31_from_local contains V10.PaperRoute.bootstrapWindow
#check_path V10.PaperRoute.theorem31_from_local excludes MajdaLi.Drivers.exists_cutEvolution
#check_path V10.PaperRoute.theorem31_from_local excludes MajdaLi.PaperFrozen.concrete_solution


#check_path V10.printed_theorem31_from_local contains V10.PaperRoute.past_window
#check_path V10.printed_theorem31_from_local contains V10.OriginalBootstrap.packet_tracking
#check_path V10.printed_theorem31_from_local contains V10.OriginalBootstrap.input_running
#check_path V10.printed_theorem31_from_local contains V10.IntegratingFactor.R63
#check_path V10.printed_theorem31_from_local contains V10.IntegratingFactor.weighted_source
#check_path V10.printed_theorem31_from_local contains MajdaLi.PacketInitial.physical_initial
#check_path V10.printed_theorem31_from_local contains MajdaLi.Compatibility.augmented_of_physical
#check_path V10.printed_theorem31_from_local contains MajdaLi.Resonance.residual_identity
#check_path V10.printed_theorem31_from_local excludes MajdaLi.Tracking.tracking_bounds
#check_path V10.printed_theorem31_from_local excludes MajdaLi.Drivers.exists_cutEvolution
#check_path V10.printed_theorem31_from_local excludes MajdaLi.FinalConstruction.exact_singlePackets_of_envelopes
#check_path V10.printed_theorem31_from_local contains MajdaLi.PaperCompact.exact_gradient_identity
#check_path V10.printed_theorem31_from_local contains MajdaLi.Scales.centerLower_monotone_and_sup
#check_path V10.printed_theorem31_from_local contains V10.PaperRoute.OriginalSupport.support_of_physical
#check_path V10.printed_theorem31_from_local contains V10.PaperRoute.OriginalSupport.R73
#check_path V10.printed_theorem31_from_local contains V10.PaperRoute.OriginalSupport.duhamel
#check_path V10.printed_theorem31_from_local contains V10.PaperRoute.zero_of_integral_gronwall
#check_path V10.printed_theorem31_from_local excludes MajdaLi.Cone.gradient_zero_outside
#check_path V10.li_estimate_false_from_local contains V10.ConeEnergy.lemma25
#check_path V10.li_estimate_false_from_local contains V10.compactMaximumForLi
#check_path V10.li_estimate_false_from_local excludes MajdaLi.Drivers.exists_cutEvolution
#check_path V10.PaperRoute.invoke_quoted69 contains V10.PaperRoute.quoted69_hypotheses
#check_path V10.PaperRoute.invoke_quoted69 excludes MajdaLi.Drivers.exists_cutEvolution
#check_path V10.PaperRoute.higher_level_reaches_window contains V10.PaperRoute.lower_order_on
#check_path V10.PaperRoute.higher_level_reaches_window excludes V10.ConeEnergy.physical_unique
#check_path V10.PaperRoute.selected_smooth_of_higher_local contains V10.PaperRoute.higher_level_reaches_window
#check_path V10.Higher.smooth_gluing contains MajdaLi.TracedCones.relative_sum_cases
#check_path V10.printed_theorem31_from_local contains MajdaLi.TracedCones.relative_sum_cases
#check_path V10.PaperRoute.sp1_finite_from_quote contains V10.PaperRoute.contained_continuation_from_quote
#check_path V10.PaperRoute.sp1_finite_from_quote contains V10.SobolevContinuation.uniform_of_energy_ineq
#check_path V10.PaperRoute.packet_SP1_to_SP7 contains V10.PaperRoute.errorRate_at_threshold
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.theorem69_from_standard_results
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.short_time_in_compact
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.continuation_by_restart
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.compact_quadratic_bounds
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.energy_comparison_of_bounds
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.energy_inequality_from_tools
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.energy_identity_on_slab
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.regularized_sobolev_jet
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.difference_kernel_bound_from_young
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.compact_symmetrizer_bounds
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.tame_forcing_on_lifetime
#check_path V10.printed_theorem31_from_citations contains V10.SobolevMollifier.energy_identity_by_mollification
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.invoke_quoted69
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.localInput_from_quoted69
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.energy_bounds_from_quote
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.OriginalSupport.R73
#check_path V10.printed_theorem31_from_citations contains V10.PaperRoute.packedFromLocal
#check_path V10.printed_theorem31_from_citations contains MajdaLi.TracedCones.relative_sum_cases
#check_path V10.printed_theorem31_from_citations excludes MajdaLi.Drivers.exists_cutEvolution
#check_path V10.printed_theorem31_from_citations excludes MajdaLi.Cone.gradient_zero_outside
#check_path V10.printed_theorem31_from_citations excludes MajdaLi.FinalConstruction.exact_singlePackets_of_envelopes
#check_path V10.PaperRoute.packed_regularities_from_citations contains V10.PaperRoute.packedFromLocal
#check_path V10.PaperRoute.packed_regularities_from_citations contains V10.PaperRoute.higher_level_reaches_window
#check_path V10.PaperRoute.packed_regularities_from_citations contains V10.PaperRoute.h3_uniqueness_for_packet
#check_path V10.PaperRoute.packed_regularities_from_citations contains V10.ConeEnergy.physical_unique_via_lemma25
#check_path V10.PaperRoute.packed_regularities_from_citations contains V10.PaperRoute.joint_smooth_from_spatial_time
#check_path V10.PaperRoute.packed_regularities_from_citations contains V10.Higher.smooth_gluing
#check_path V10.PaperRoute.packed_regularities_from_citations excludes V10.PaperRoute.second_of_selected_local_packets
#check_path V10.li_estimate_false_from_citations contains V10.PaperRoute.assemblyPacket
