import BtcLean.Impl.ISA.RV64.Chain.MerkleRound
import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerklePadded
import BtcLean.Impl.ISA.X86.Chain.MerkleScan
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The last hash of an odd level in Core's merkle computation on x86-64

  A round repeats the last hash of an odd level. This file has the case of a vector with place
  for one more hash.

  Checked claims:
  * `leads_even`: an even level stays the same.
  * `leads_append`: a vector with place for one more hash gets its last hash twice.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Level offsets_ne owned_slice part_slice foldLevel_odd words_same
  changes_parts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs v b c : Word}
  {n cap size : Nat} {m heap : Memory} {r u : Nat → Word} {g : Flags} {xs : List Hash256}
  {f : Bool}

set_option maxRecDepth 65536 in
/-- An even level needs no more hashes. -/
theorem leads_even (site : MerkleSite p H v b n cap r m) (even : xs.length % 2 = 0)
    (stage : MerkleStage p H fs v b n cap r m c size xs f u heap) (u3 : u 3 = 1#64)
    (u8 : u 8 = c) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 105#64, u, g, heap, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 112#64) fs
        (MerklePadded p H fs v b n cap r m xs f)) := by
  obtain ⟨saved, level, ⟨u4, u5, u12, u14, u15, df⟩⟩ := stage
  have code' := saved.code .computeMerkleRoot
  have last := level.row.last
  have vector := site.vector
  x_run code' 112
  refine reached ⟨by x_fact, c, size, xs, ⟨saved, level, ?_⟩, by x_fact, by x_fact, even,
    Nat.le_refl _, by omega, rfl⟩
  constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- An odd level gets its last hash twice. The place behind the hashes is free. -/
theorem leads_append (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (some : 1 < xs.length) (odd : xs.length % 2 = 1) (place : xs.length < size)
    (stage : MerkleStage p H fs v b n cap r m c size xs f u heap) (u3 : u 3 = 1#64)
    (u13 : u 13 = c + BitVec.ofNat 64 (32 * xs.length)) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 317#64, u, g, heap, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 112#64) fs
        (MerklePadded p H fs v b n cap r m xs f)) := by
  obtain ⟨saved, level, ⟨u4, u5, u12, u14, u15, df⟩⟩ := stage
  have saved' := saved
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved'
  have code' := code .computeMerkleRoot
  have level' := level
  obtain ⟨⟨first, last, full, own, wrap, live, fit, row⟩, _, _, _, _, _, _, _, _, _⟩ := level'
  have vector := site.vector
  have ⟨guard, guardFixed, _, _, _⟩ := host
  have stack := site.stack
  have gap := site.one
  have more : c + BitVec.ofNat 64 (32 * (xs.length + 1)) = c + BitVec.ofNat 64 (32 * xs.length) +
      32#64 := by rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  x_run code' 323 448
  refine leads_branch (fun yes => absurd yes.symm (offsets_ne (by omega) (by omega))) fun _ => ?_
  obtain ⟨d, at_⟩ : ∃ d, c + BitVec.ofNat 64 (32 * (xs.length - 1)) = d := ⟨_, rfl⟩
  have next : c + BitVec.ofNat 64 (32 * xs.length) = d + 32#64 := by
    rw [← at_, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have own64 : Owned (reads p) (writes p) 1 (d, 64) :=
    at_ ▸ owned_slice own (o := 32 * (xs.length - 1)) (k := 64) (by omega)
  have part : Part (d, 64) (c, 32 * size) := at_ ▸ part_slice (by omega)
  have offStack : Apart (r 4 - 4312#64, 4320) (d, 64) :=
    ((level.apart site.stackTaken site.two.symm).symm).mono_right part
  have offVector : Apart (v, 24) (d, 64) :=
    ((level.apart site.vectorTaken site.three.symm).symm).mono_right part
  rw [next] at last u13
  x_run code' 345
  refine leads_pause (known := fun mid => Changes [(d + 32#64, 32)] heap mid ∧
    Copy heap mid (d + 32#64) d 32 ∧ InsertSaved p fs r m mid ∧ readLE mid v 8 = c ∧
    readLE mid (v + 8#64) 8 = d + 32#64 ∧
    readLE mid (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size)) ⟨by region, ?_, ?_, ?_⟩ ?_
  · refine fun i lt => words_same ?_ ?_ ?_ ?_ i lt
    all_goals x_fact
  · constructor <;> x_fact
  · exact ⟨by x_fact, by x_fact, by x_fact⟩
  clear code' code back s15 s14 s13 s12 s5 s3 sg
  rintro mid ⟨copied, same, saved, first', last', full'⟩
  have now := fun fin => level.append site.view odd place (mid := mid) (out := fin)
    (changes_parts copied (by rw [next]; simp [Part.refl])) (by rw [at_, next]; exact same)
  clear copied same
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .computeMerkleRoot
  x_run code' 112
  refine leads_pause (known := fun fin => Changes [(v, 24)] mid fin ∧ InsertSaved p fs r m fin ∧
    readLE fin v 8 = c ∧ readLE fin (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * (xs.length + 1)) ∧
    readLE fin (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size)) ⟨by region, ?_, ?_, ?_, ?_⟩ ?_
  · constructor <;> x_fact
  · x_fact
  · rw [more, next]
    x_fact
  · x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg first' last' full'
  rintro fin ⟨stores, saved, first', last', full'⟩
  have twice : foldLevel (xs ++ [xs[xs.length - 1]]) = foldLevel xs := by
    have := foldLevel_odd odd (List.ne_nil_of_length_pos (by omega))
    rwa [List.getLast_eq_getElem] at this
  have count : (xs ++ [xs[xs.length - 1]]).length = xs.length + 1 := by simp
  refine reached ⟨by x_fact, c, size, _, ⟨saved, now fin stores first' last' full', ?_⟩,
    by x_fact, ?_, by omega, by omega, by omega, twice⟩
  · constructor <;> x_fact
  · rw [count, more, next]
    x_fact

end BtcLean.Impl.ISA.X86.Chain
