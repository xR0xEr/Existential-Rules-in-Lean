/-
Copyright 2026 Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PossiblyInfiniteTrees.PossiblyInfiniteList.PossiblyInfiniteList

namespace PossiblyInfiniteList

section Finite

/-- A possibly infinite list is finite if and only if its suffix is finite. -/
public theorem finite_iff_finite_suffix
    {xs ys : PossiblyInfiniteList α}
    (suf : ys <:+ xs) : xs.finite ↔ ys.finite := by
  obtain ⟨m, rfl⟩ := IsSuffix_iff.mp suf
  simp only [finite, get?_drop]
  constructor <;> rintro ⟨n, hn⟩
  · exact ⟨n, get?_eq_none_of_le_of_eq_none hn _ (Nat.le_add_left n m)⟩
  · exact ⟨m + n, hn⟩

public theorem toList_of_finite_drop_eq_iff {xs ys : PossiblyInfiniteList α} (hxs : xs.finite) (hys : ys.finite) (n : Nat):
    ys.drop n = xs ↔ (ys.toList_of_finite hys).drop n = xs.toList_of_finite hxs := by
  rw [List.ext_getElem?_iff]
  simp only [List.getElem?_drop, getElem?_toList_of_finite, ← get?_drop]
  exact PossiblyInfiniteList.ext_iff

/-- Converting finite possibly infinite lists to ordinary lists preserves the suffix relation in both directions. -/
public theorem toList_of_finite_suffix_iff
    {xs ys : PossiblyInfiniteList α} (hxs : xs.finite) (hys : ys.finite) :
    xs <:+ ys ↔ xs.toList_of_finite hxs <:+ ys.toList_of_finite hys := by
  rw [PossiblyInfiniteList.IsSuffix_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [← (toList_of_finite_drop_eq_iff hxs hys n).mp hn]
    exact List.drop_suffix n _
  · intro hs
    exact ⟨_, (toList_of_finite_drop_eq_iff hxs hys _).mpr (List.suffix_iff_eq_drop.mp hs).symm⟩

public theorem from_list_suffix_iff_toList_of_finite
    {xs : List α} {ys : PossiblyInfiniteList α}
    (hys : ys.finite) :
    from_list xs <:+ ys ↔ xs <:+ ys.toList_of_finite hys := by
  simpa only [toList_of_finite_after_from_list] using
    (toList_of_finite_suffix_iff (finite_from_list (l := xs)) hys)

-- NOTE: MIGHT NOT BE NEEDED, but probably still nice to have
theorem toList_of_finite_suffix_iff_from_list
    {xs : PossiblyInfiniteList α} {ys : List α}
    (hxs : xs.finite) :
    xs <:+ from_list ys ↔ xs.toList_of_finite hxs <:+ ys := by
  simpa only [toList_of_finite_after_from_list] using
    (toList_of_finite_suffix_iff hxs (finite_from_list (l := ys)))

end Finite

section FromList

-- NOTE: MIGHT NOT BE NEEDED, but probably still nice to have
/-- Converting lists to possibly infinite lists preserves the suffix relation in both directions. -/
public theorem from_list_suffix_iff {xs ys : List α} :
    (from_list xs) <:+ (from_list ys) ↔ xs <:+ ys  := by
  simpa only [toList_of_finite_after_from_list] using
    (toList_of_finite_suffix_iff (finite_from_list (l := xs))
      (finite_from_list (l := ys)))


end FromList

end PossiblyInfiniteList
