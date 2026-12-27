import BtcLean.Impl.ISA.RV64.Chain.Connect.CleanState
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptRow
import BtcLean.Impl.ISA.RV64.Chain.Connect.UndoDispose
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# `ConnectBlock` returns the scripts of one vector of spent outputs

The function goes over the outputs of one transaction and frees the block of every script that has
one.

Checked claims:

* `cleanOutput`: one output of the vector.
* `cleanOutputs`: all outputs from the output `k` on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word} {r u w : Nat → Word}
  {m heap : Memory} {gone : List (Word × Nat)} {D b : Word} {count j k : Nat}
  {outs : List (List UInt8 × Word)}

/-- The registers of the loop over the data for the script checks, at the object `j`. -/
structure CleanRegs (r u : Nat → Word) (D : Word) (count j : Nat) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 3120#64
  /-- The first object. -/
  u8 : u 8 = D
  /-- The size of a script without a block. -/
  u19 : u 19 = 28#64
  /-- The object. -/
  u20 : u 20 = D + BitVec.ofNat 64 (296 * j)
  /-- The end of the objects. -/
  u22 : u 22 = D + BitVec.ofNat 64 (296 * count)
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

/-- The registers survive code that keeps them. -/
theorem CleanRegs.after (h : CleanRegs r u D count j)
    (kept : Keeps [2, 3, 4, 8, 19, 20, 22] w u) : CleanRegs r w D count j where
  u2 := (kept 2 (by decide)).trans h.u2
  u8 := (kept 8 (by decide)).trans h.u8
  u19 := (kept 19 (by decide)).trans h.u19
  u20 := (kept 20 (by decide)).trans h.u20
  u22 := (kept 22 (by decide)).trans h.u22
  kept k mem := (kept k (by revert k; decide)).trans (h.kept k mem)

/-- The registers at the next object. -/
theorem CleanRegs.next (h : CleanRegs r u D count j)
    (u20 : w 20 = D + BitVec.ofNat 64 (296 * (j + 1)))
    (kept : Keeps [2, 3, 4, 8, 19, 22] w u) : CleanRegs r w D count (j + 1) where
  u2 := (kept 2 (by decide)).trans h.u2
  u8 := (kept 8 (by decide)).trans h.u8
  u19 := (kept 19 (by decide)).trans h.u19
  u20 := u20
  u22 := (kept 22 (by decide)).trans h.u22
  kept k mem := (kept k (by revert k; decide)).trans (h.kept k mem)

/-- The places and sizes of the scripts. -/
abbrev outputScripts (outs : List (List UInt8 × Word)) : List (Word × Nat) :=
  outs.map fun x => (x.2, x.1.length)

/-- The blocks of the vector. -/
theorem outputRanges_eq (b : Word) (outs : List (List UInt8 × Word)) :
    outputRanges b outs = (b, 40 * outs.length) :: rowBlocks (outputScripts outs) := by
  simp only [outputRanges, rowBlocks, List.flatMap_map]

/-- What the loop knows about the vector and about the memory at the start. -/
def CleanVector (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (b : Word)
    (outs : List (List UInt8 × Word)) (gone : List (Word × Nat)) (m : Memory) : Prop :=
  OutputsAt p H b outs m ∧ (∀ x ∈ outputRanges b outs, Apart x (connectStack r)) ∧
    ∀ g ∈ gone, ∀ x ∈ outputRanges b outs, Apart g x

/-- The script of one output. -/
theorem cleanOutput (cover : lib.Covers (heapLibrary H)) (host : Host p lib cell m)
    (code : Loaded p connectFrees m) (stack : Owned p.readable p.writable 16 (connectStack r))
    (vector : CleanVector p H r b outs gone m) (more : k < outs.length)
    (regs : CleanRegs r u D count j) (u9 : u 9 = b + BitVec.ofNat 64 (40 * k))
    (u21 : u 21 = b + BitVec.ofNat 64 (40 * outs.length))
    (now : Freed H r m (gone ++ rowBlocks ((outputScripts outs).take k)) heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4140#64, u, heap⟩ fun out =>
      (CleanRegs r out.regs D count j ∧ out.regs 9 = b + BitVec.ofNat 64 (40 * (k + 1)) ∧
          out.regs 21 = b + BitVec.ofNat 64 (40 * outs.length) ∧
            Freed H r m (gone ++ rowBlocks ((outputScripts outs).take (k + 1))) out.mem) ∧
        (k + 1 < outs.length ∧ out.pc = coreRV64ConnectBlockBase + 4140#64 ∨
          k + 1 = outs.length ∧ out.pc = coreRV64ConnectBlockBase + 4164#64) := by
  obtain ⟨outputs, offStack, apart⟩ := vector
  have more' : k < (outputScripts outs).length := by simpa using more
  have held := outputs.scripts k more'
  have row : (outputScripts outs)[k] = (outs[k].2, outs[k].1.length) := by simp
  rw [row] at held
  have gaps : ((b, 40 * outs.length) :: rowBlocks (outputScripts outs)).Pairwise Apart := by
    rw [← outputRanges_eq]
    exact outputs.gaps
  have before := rowBlocks_apart gaps more'
  rw [row] at before
  have offGone : ∀ g ∈ gone ++ rowBlocks ((outputScripts outs).take k),
      Apart g (b, 40 * outs.length) ∧ ∀ x ∈ scriptBlock outs[k].2 outs[k].1.length, Apart g x := by
    intro g mem
    rcases List.mem_append.mp mem with mem | mem
    · rw [outputRanges_eq] at apart
      refine ⟨apart g mem _ (.head _), fun x inside => apart g mem x (.tail _ ?_)⟩
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem more', by rw [row]; exact inside⟩
    · exact before g mem
  have blocks : ∀ x ∈ scriptBlock outs[k].2 outs[k].1.length, Apart x (connectStack r) := by
    intro x inside
    refine offStack x ?_
    rw [outputRanges_eq]
    exact .tail _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem more', by rw [row]; exact inside⟩)
  have vectorOff : Apart (b, 40 * outs.length) (connectStack r) :=
    offStack _ (by rw [outputRanges_eq]; exact .head _)
  have own := outputs.own
  have wrap : b.toNat + 40 * outs.length ≤ 2 ^ 64 := own.read.1
  have part : Part (b + BitVec.ofNat 64 (40 * k + 8), 32) (b, 40 * outs.length) :=
    part_slice (by omega)
  have size := held.size_now now.since (fun g mem => (offGone g mem).1.mono_right part)
    (by simpa using ((vectorOff.symm.mono (show Part (cleanStack r) (connectStack r) by
      region)).mono_right part))
  have take : rowBlocks ((outputScripts outs).take (k + 1)) =
      rowBlocks ((outputScripts outs).take k) ++ scriptBlock outs[k].2 outs[k].1.length := by
    rw [rowBlocks_take more', row]
  have code' := code.frozen now.same
  have u2 := regs.u2
  have u19 := regs.u19
  obtain ⟨next, last⟩ := row_next (s := 40) (b := b) (j := k) (k := outs.length) (by decide)
    (by have := outputs.small; unfold largeLimit at this; omega) more
  rw [← u9] at next
  rw [← u21] at last
  have object : Owned p.readable p.writable 8 (u 9, 40) := by
    rw [u9]
    refine ⟨⟨?_, own.read.field (40 * k) 40 (by omega)⟩, own.write.field (40 * k) 40 (by omega)⟩
    have := own.aligned
    dsimp only at this ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have at_ : b + BitVec.ofNat 64 (40 * k + 8) = u 9 + 8#64 := by
    rw [u9, BitVec.add_assoc, BitVec.ofNat_add]
  rw [at_] at size part held
  rw [BitVec.add_assoc, show 8#64 + 28#64 = 36#64 from rfl] at size
  have small := held.small
  generalize place : u 9 = c at *
  generalize stop : u 21 = e at *
  rw [← u21, take, ← List.append_assoc]
  rcases Nat.lt_or_ge 28 outs[k].1.length with long | short
  · have ptr := held.block_now now.since long (fun g mem => (offGone g mem).1.mono_right part)
      (by simpa using ((vectorOff.symm.mono (show Part (cleanStack r) (connectStack r) by
        region)).mono_right part)) (fun g mem => (offGone g mem).2 _
        (mem_block.mpr ⟨long, rfl⟩)) now.sizes
    rw [ite_eq_right (by omega)] at size
    rv_run code'
    have more := toNat_sext_long (n := outs[k].1.length + 29) (by omega) small
    refine leads_branch (fun yes => absurd yes (Nat.not_le.mpr more)) fun _ => ?_
    obtain ⟨pointer, nonzero, live⟩ := ptr
    rv_run code'
    refine name_regs fun w regs' => ?_
    have w1 : w 1 = coreRV64ConnectBlockBase + 4160#64 := by subst regs'; rfl
    have w9 : w 9 = c + 40#64 := by subst regs'; rv_fact
    have w10 : w 10 = outs[k].2 := by subst regs'; rv_fact
    have w21 : w 21 = e := by subst regs'; rv_fact
    replace regs : CleanRegs r w D count j := regs.after (by
      subst regs'
      clear u2 u19
      rv_keeps)
    clear regs' u2 u19
    have below : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
    have call := leads_free (r := w) (n := outs[k].1.length) cover (by rw [w1]; decide)
      (by rw [below]; region) (w10 ▸ live)
    refine leads_handed call host.keep ?_
    rw [w1, w10, below]
    rintro q out top saved - release still
    have block : scriptBlock outs[k].2 outs[k].1.length = [(outs[k].2, outs[k].1.length)] :=
      ite_eq_right (by omega)
    rw [block] at blocks
    have now := now.freed release still (blocks _ (.head _)) (by omega)
    rw [block]
    have code' := code.frozen now.same
    have q9 : q 9 = c + 40#64 := (saved 9 (by decide)).trans w9
    have q21 : q 21 = e := (saved 21 (by decide)).trans w21
    replace regs := regs.after (w := q) (by rv_keeps)
    clear w1 w9 w10 w21 call below top saved release still
    rv_run code'
    refine leads_branch (fun yes => ?_) fun no => ?_
    · rw [next] at yes
      exact .done ⟨⟨regs.after (by clear q9 q21; rv_keeps), by rw [← next]; rv_fact, by rv_fact,
        now⟩, .inr ⟨last.mp yes, rfl⟩⟩
    · rw [next] at no
      refine .done ⟨⟨regs.after (by clear q9 q21; rv_keeps), by rw [← next]; rv_fact, by rv_fact,
        now⟩, .inl ⟨?_, rfl⟩⟩
      have := mt last.mpr no
      omega
  · rw [ite_eq_left short] at size
    rv_run code'
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd short no
    rv_run code'
    have none : scriptBlock outs[k].2 outs[k].1.length = [] := ite_eq_left short
    rw [none, List.append_nil]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · rw [next] at yes
      exact .done ⟨⟨regs.after (by clear u2 u19; rv_keeps), by rw [← next]; rv_fact, by rv_fact,
        now⟩, .inr ⟨last.mp yes, rfl⟩⟩
    · rw [next] at no
      refine .done ⟨⟨regs.after (by clear u2 u19; rv_keeps), by rw [← next]; rv_fact, by rv_fact,
        now⟩, .inl ⟨?_, rfl⟩⟩
      have := mt last.mpr no
      omega

/-- All outputs from the output `k` on. -/
theorem cleanOutputs {u : Nat → Word} {heap : Memory} {k : Nat}
    (cover : lib.Covers (heapLibrary H)) (host : Host p lib cell m)
    (code : Loaded p connectFrees m) (stack : Owned p.readable p.writable 16 (connectStack r))
    (vector : CleanVector p H r b outs gone m) (more : k < outs.length)
    (regs : CleanRegs r u D count j) (u9 : u 9 = b + BitVec.ofNat 64 (40 * k))
    (u21 : u 21 = b + BitVec.ofNat 64 (40 * outs.length))
    (now : Freed H r m (gone ++ rowBlocks ((outputScripts outs).take k)) heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4140#64, u, heap⟩ fun out =>
      CleanRegs r out.regs D count j ∧ Freed H r m (gone ++ rowBlocks (outputScripts outs))
        out.mem ∧ out.pc = coreRV64ConnectBlockBase + 4164#64 := by
  refine (cleanOutput cover host code stack vector more regs u9 u21 now).bind ?_
  rintro ⟨pc, q, out⟩ ⟨⟨regs', q9, q21, now'⟩, (⟨less, rfl⟩ | ⟨last, rfl⟩)⟩
  · exact cleanOutputs cover host code stack vector less regs' q9 q21 now'
  · rw [last, List.take_of_length_le (by simp)] at now'
    exact .done ⟨regs', now', rfl⟩
termination_by outs.length - k

end BtcLean.Impl.ISA.RV64.Chain
