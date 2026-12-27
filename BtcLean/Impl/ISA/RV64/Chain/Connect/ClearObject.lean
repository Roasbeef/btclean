import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Rule
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.Places
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# A cleared object for the script checks

`ConnectBlock` makes one object of 296 bytes for each transaction. The compiler clears the whole
object and then clears most of its fields once more.

Checked claims:

* `Clearing.again`: a cleared object stays cleared when the function clears a part again.
* `leads_clearing`: a call of `memset` for a part.
* `clearObject`: the function clears one object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {r u w : Nat → Word} {cell a : Word} {j k : Nat}
  {m mid heap out : Memory} {post : State → Prop}

/-- Only the object at `a` and the stack of the called function have changed. -/
abbrev Cleaned (r : Nat → Word) (a : Word) (m heap : Memory) : Prop :=
  Changes [(a, 296), (r 2 - 7216#64, 4096)] m heap

/-- The function clears a part of a cleared object again. -/
theorem Clearing.again (old : Zeros mid a 296) (stores : Changes [(a + BitVec.ofNat 64 j, k),
    (r 2 - 7216#64, 4096)] mid out) (zeros : Zeros out (a + BitVec.ofNat 64 j) k)
    (gap : Apart (r 2 - 7216#64, 4096) (a, 296)) : Zeros out a 296 := by
  intro i lt
  by_cases hit : Hits (a + BitVec.ofNat 64 j, k) (a + BitVec.ofNat 64 i)
  · have := zeros _ hit
    rwa [← word, Heap.offset] at this
  · refine (stores _ (outside_iff.mpr ?_)).trans (old i lt)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hit, fun other => gap _ other (hits_offset lt)⟩

/-- A call of `memset` for a part of the object, and the rest of the function. -/
theorem leads_clearing (host : Host p lib cell mid) (stack : Owned p.readable p.writable 16
    (r 2 - 7216#64, 4096)) (dst : Owned p.readable p.writable 1 (a + BitVec.ofNat 64 j, k))
    (gap : Apart (r 2 - 7216#64, 4096) (a, 296)) (w2 : w 2 = r 2 - 3120#64)
    (link : (w 1).toNat % 2 = 0) (w10 : w 10 = a + BitVec.ofNat 64 j) (w11 : w 11 = 0#64)
    (w12 : w 12 = BitVec.ofNat 64 k) (fit : j + k ≤ 296) (old : Cleaned r a heap mid)
    (zeros : Zeros mid a 296 ∨ j = 0 ∧ k = 296)
    (next : ∀ q out, q 2 = w 2 → Keeps CoreSha.saved q w → Cleaned r a heap out →
      Zeros out a 296 → Frozen p mid out → Leads p lib ⟨w 1, q, out⟩ post) :
    Leads p lib ⟨396960#64, w, mid⟩ post := by
  have low : w 2 - 4096#64 = r 2 - 7216#64 := by rw [w2, BitVec.sub_sub]; rfl
  have part : Part (a + BitVec.ofNat 64 j, k) (a, 296) := part_slice fit
  have call := leads_clear (r := w) (m := mid) (n := k) (be := 1) host.bytes link
    (by rw [low]; exact stack) w12 w11 (by omega) (w10 ▸ dst)
    (by rw [low, w10]; exact gap.mono_right part)
  refine leads_after call host.keep ?_
  rw [low, w10]
  rintro q out top kept stores ⟨-, zeros'⟩ still
  refine next q out top kept (fun x off => (stores x ?_).trans (old x off)) ?_ still
  · rw [outside_iff] at off ⊢
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at off ⊢
    exact ⟨fun hit => off.1 (part x hit), off.2⟩
  · rcases zeros with zeros | ⟨rfl, rfl⟩
    · exact Clearing.again zeros stores zeros' gap
    · rwa [BitVec.add_zero] at zeros'

/-- The registers that the loop over the objects needs. -/
abbrev clearKept : List Nat := [2, 3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The code from the offset `o` on calls `memset` for the `k` bytes at the distance `j` in the
object, and the call returns to the offset `o'`. The register for the object changes from the
distance `d` to `d'`. -/
def ClearRun (p : Permissions) (lib : Library) (r : Nat → Word) (a o o' d d' : Word)
    (j k : Nat) : Prop :=
  ∀ (w : Nat → Word) (mid : Memory) (post : State → Prop), Loaded p connectFrames mid →
    w 2 = r 2 - 3120#64 → w 8 = a + d →
      (∀ v : Nat → Word, v 1 = coreRV64ConnectBlockBase + o' → v 10 = a + BitVec.ofNat 64 j →
        v 11 = 0#64 → v 12 = BitVec.ofNat 64 k → v 8 = a + d' → Keeps clearKept v w →
          Leads p lib ⟨396960#64, v, mid⟩ post) →
        Leads p lib ⟨coreRV64ConnectBlockBase + o, w, mid⟩ post

/-- Run such code. -/
macro (name := clearRun) "clear_run" : tactic => `(tactic| (
  intro w mid post code' w2 w8 next
  rv_run code'
  exact next _ rfl (by rv_fact) rfl rfl (by rv_fact) (by rv_keeps)))

/-- The function has cleared a part of the object. Its register for the object has the distance
`d`. -/
def Cleared (p : Permissions) (r : Nat → Word) (a d : Word) (u : Nat → Word) (heap : Memory)
    (w : Nat → Word) (mid : Memory) : Prop :=
  (Keeps clearKept w u ∧ w 8 = a + d) ∧ Cleaned r a heap mid ∧ Frozen p heap mid

/-- One part, and the rest of the function. -/
theorem clearNext {o o' d d' : Word} (run : ClearRun p lib r a o o' d d' j k)
    (host : Host p lib cell heap) (code : Linked p CoreConnectRV64.image heap)
    (stack : Owned p.readable p.writable 16 (r 2 - 7216#64, 4096))
    (dst : Owned p.readable p.writable 1 (a + BitVec.ofNat 64 j, k))
    (gap : Apart (r 2 - 7216#64, 4096) (a, 296)) (u2 : u 2 = r 2 - 3120#64)
    (even : (coreRV64ConnectBlockBase + o').toNat % 2 = 0) (fit : j + k ≤ 296)
    (now : Cleared p r a d u heap w mid) (zeros : Zeros mid a 296 ∨ j = 0 ∧ k = 296)
    (next : ∀ q out, Cleared p r a d' u heap q out → Zeros out a 296 →
      Leads p lib ⟨coreRV64ConnectBlockBase + o', q, out⟩ post) :
    Leads p lib ⟨coreRV64ConnectBlockBase + o, w, mid⟩ post := by
  obtain ⟨⟨kept, w8⟩, clean, same⟩ := now
  have w2 := (kept 2 (by decide)).trans u2
  refine run w mid post (connectFrames_loaded ((code.frozen same) .connectBlock)) w2 w8 ?_
  intro v v1 v10 v11 v12 v8 kept'
  refine leads_clearing (host.frozen same) stack dst gap ((kept' 2 (by decide)).trans w2)
    (by rw [v1]; exact even) v10 v11 v12 fit clean zeros ?_
  intro q out top saved clean zeros still
  rw [v1]
  refine next q out ⟨⟨fun z mem => ?_, (saved 8 (by decide)).trans v8⟩, clean, same.trans still⟩
    zeros
  refine .trans ?_ ((kept' z mem).trans (kept z mem))
  by_cases two : z = 2
  · rw [two, top]
  · exact saved z (by revert z; decide)

set_option maxRecDepth 65536 in
/-- The function clears one object. -/
theorem clearObject (host : Host p lib cell heap) (code : Linked p CoreConnectRV64.image heap)
    (stack : Owned p.readable p.writable 16 (r 2 - 7216#64, 4096))
    (own : Owned p.readable p.writable 8 (a, 296)) (gap : Apart (r 2 - 7216#64, 4096) (a, 296))
    (u2 : u 2 = r 2 - 3120#64) (u8 : u 8 = a) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1472#64, u, heap⟩
      (Reached (coreRV64ConnectBlockBase + 1646#64) fun q out => Cleared p r a 296#64 u heap q out ∧
        Zeros out a 296) := by
  refine clearNext (o' := 1488#64) (d := 0#64) (d' := 0#64) (j := 0) (k := 296) (by clear_run) host
    code stack (by region) gap u2 (by decide) (by decide)
    ⟨⟨fun _ _ => rfl, by rw [u8, BitVec.add_zero]⟩, fun _ _ => rfl, .refl⟩ (.inr ⟨rfl, rfl⟩) ?_
  intro q out now zeros
  refine clearNext (o' := 1504#64) (d' := 0#64) (j := 0) (k := 32) (by clear_run) host code
    stack (by region) gap u2 (by decide) (by decide) now (.inl zeros) ?_
  clear now zeros
  intro q out now zeros
  refine clearNext (o' := 1522#64) (d' := 0#64) (j := 32) (k := 32) (by clear_run) host code
    stack (by region) gap u2 (by decide) (by decide) now (.inl zeros) ?_
  clear now zeros
  intro q out now zeros
  refine clearNext (o' := 1540#64) (d' := 0#64) (j := 64) (k := 32) (by clear_run) host code
    stack (by region) gap u2 (by decide) (by decide) now (.inl zeros) ?_
  clear now zeros
  intro q out now zeros
  refine clearNext (o' := 1558#64) (d' := 0#64) (j := 96) (k := 32) (by clear_run) host code
    stack (by region) gap u2 (by decide) (by decide) now (.inl zeros) ?_
  clear now zeros
  intro q out now zeros
  refine clearNext (o' := 1576#64) (d' := 0#64) (j := 128) (k := 32) (by clear_run) host code
    stack (by region) gap u2 (by decide) (by decide) now (.inl zeros) ?_
  clear now zeros
  intro q out now zeros
  refine clearNext (o' := 1594#64) (d' := 0#64) (j := 161) (k := 32) (by clear_run) host code
    stack (by region) gap u2 (by decide) (by decide) now (.inl zeros) ?_
  clear now zeros
  intro q out now zeros
  refine clearNext (o' := 1612#64) (d' := 0#64) (j := 193) (k := 32) (by clear_run) host code
    stack (by region) gap u2 (by decide) (by decide) now (.inl zeros) ?_
  clear now zeros
  intro q out now zeros
  refine clearNext (o' := 1634#64) (d' := 296#64) (j := 225) (k := 32) (by clear_run) host code
    stack (by region) gap u2 (by decide) (by decide) now (.inl zeros) ?_
  clear now zeros
  intro q out now zeros
  obtain ⟨⟨kept, q8⟩, clean, same⟩ := now
  have code' := connectFrames_loaded ((code.frozen same) .connectBlock)
  rv_run code' 330
  refine leads_pause (known := fun mid => Changes [(a + 264#64, 24)] out mid ∧
    readLE mid (a + 264#64) 8 = 0#64 ∧ readLE mid (a + 272#64) 8 = 0#64 ∧
      readLE mid (a + 280#64) 8 = 0#64) ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, one, two, three⟩
  have still := changes_frozen (p := p) stores (by simpa using by region)
  refine .done ⟨rfl, ⟨⟨kept, q8⟩, fun x off => ?_, same.trans still⟩, fun i lt => ?_⟩
  · refine (stores x (outside_iff.mpr ?_)).trans (clean x off)
    simp only [List.mem_singleton, forall_eq]
    exact fun hit => outside_iff.mp off _ (.head _)
      (part_slice (o := 264) (n := 296) (k := 24) (by decide) x hit)
  · have piece {o : Nat} (read : readLE mid (a + BitVec.ofNat 64 o) 8 = 0#64)
        (at_ : o ≤ i ∧ i < o + 8) : mid (a + BitVec.ofNat 64 i) = 0 := by
      have byte := readLE_byte mid (a + BitVec.ofNat 64 o) (w := 8) (i := i - o) (by decide)
        (by omega)
      rw [read, word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' at_.1] at byte
      exact byte.symm.trans (by simp)
    by_cases at₁ : 264 ≤ i ∧ i < 272
    · exact piece one at₁
    by_cases at₂ : 272 ≤ i ∧ i < 280
    · exact piece two at₂
    by_cases at₃ : 280 ≤ i ∧ i < 288
    · exact piece three at₃
    refine (stores _ (outside_iff.mpr ?_)).trans (zeros i lt)
    simp only [List.mem_singleton, forall_eq]
    have here : Hits (a + BitVec.ofNat 64 i, 1) (a + BitVec.ofNat 64 i) := by simp [Hits]
    intro hit
    rcases Nat.lt_or_ge i 264 with low | high
    · exact slice_apart (o := i) (k := 1) (q := 264) (j := 24) low (by decide) _ hit here
    · exact slice_apart (o := 264) (k := 24) (q := i) (j := 1) (by omega) (by omega) _ here hit

end BtcLean.Impl.ISA.RV64.Chain
