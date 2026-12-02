import Clipping
import Energy
import Gap
import HaarDistance

open MO503885 OMA.S_mo_503885

theorem OMA.solution : type_of% @OMA.S_mo_503885.main := by
  intro G _ _ μ h0 hm hL
  classical
  have he : tv μ (convo μ μ) ≤ 1/20 := by
    rw [tv_comm]
    unfold tv
    linarith only [hL]
  obtain ⟨C⟩ := exists_clipping μ h0 hm he
  have ht := clipping_profile_bound C hm h0 he
  obtain ⟨H,hout,hholes⟩ :=
    profile_subgroup_weighted C.f C.f0 C.f1 (clipping_mass_pos C) ht
  refine ⟨H, ?_⟩
  have hh := clipping_haar_weighted_distance μ C H ((4/3)*pair C.f (profileS C.f)) hout hholes
  have hb := clipping_direct_budget C hm h0
  have htv : tv μ (unifOn H) ≤ 5*tv μ (convo μ μ) := by
    nlinarith only [hh,hb,tv_nonneg μ (convo μ μ)]
  rw [tv_comm μ (convo μ μ)] at htv
  unfold tv at htv
  linarith only [htv]
