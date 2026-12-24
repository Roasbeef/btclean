import BtcLean.Impl.ISA.X86.CheckSigDeleteStore

/-!
  # The new script's block on x86-64

  The new script starts inside its object. When it outgrows that space
  or its block, FindAndDelete obtains a larger block and stores the new
  address and capacity in the object.

  Checked claims:
  * The object in its new block holds the same bytes.
  * Eighteen growth steps are enough for every script code that the
    interpreter accepts.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m m2 m3 m4 start : Memory} {fs sp back script data src a cur : Word}
  {mine news os : List (Word × Nat)} {k n c cap total steps : Nat} {g : Nat → Word}
  {out new : List UInt8}

/-- Enough requests remain for a script of the given length. Each growth
multiplies the capacity by at least three halves. -/
def GrowthLeft (total cap steps : Nat) : Prop := total * 2 ^ steps ≤ max cap 28 * 3 ^ steps

/-- The result may still have to grow, so a request remains. -/
theorem GrowthLeft.some (h : GrowthLeft total cap steps) (more : max cap 28 < total) :
    ∃ rest, steps = rest + 1 := by
  cases steps with
  | zero => simp [GrowthLeft] at h; omega
  | succ rest => exact ⟨rest, rfl⟩

/-- One growth uses one request. -/
theorem GrowthLeft.next (h : GrowthLeft total cap (steps + 1)) (more : max cap 28 < n) :
    GrowthLeft total (slack n) steps := by
  unfold GrowthLeft at *
  have grown : 3 * max cap 28 ≤ 2 * max (slack n) 28 := by unfold slack; omega
  have step := Nat.mul_le_mul_right (3 ^ steps) grown
  rw [pow_succ, pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  rw [Nat.mul_assoc, Nat.mul_assoc] at step
  omega

/-- Eighteen requests are enough for 32,768 bytes. -/
theorem growthLeft_start (small : total ≤ 32768) : GrowthLeft total 0 18 := by
  unfold GrowthLeft
  norm_num
  omega

/-- Bytes of the old script that the deletion keeps. They lie on the stack
or in a block that is not the new script's. -/
structure DeleteKept (H : Heap (Data p)) (S : Word × Nat) (start : Memory)
    (mine : List (Word × Nat)) (sp src : Word) (new : List UInt8) : Prop where
  /-- Where they are. -/
  inside : ∃ b ∈ S :: mine, Part (src, new.length) b
  /-- They are not in the frame. -/
  frame : Apart (deleteRange sp) (src, new.length)
  /-- They were in use at the start. -/
  own : H.Owned start src new.length
  /-- Their values. -/
  bytes : ShaReply.argument start src (word new.length) = new
  /-- Counts are 31-bit integers. -/
  small : new.length < 2 ^ 31

/-- They can be copied at any point of the scan. -/
theorem DeleteKept.source (h : DeleteKept H S start mine sp src new)
    (ses : Session p H lib S base fs)
    (mem : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news k g sp fs back script
      cur m) : DeleteSource p m sp src data cap new := by
  have value : (word new.length).toNat = new.length := Counts.value (by have := h.small; omega)
  obtain ⟨b, own, part⟩ := h.inside
  have own2 : b ∈ S :: (scriptBlocks data cap ++ mine) := by
    rcases List.mem_cons.mp own with rfl | own <;> simp [*]
  refine ⟨ses.readable mem.work (r := (src, new.length)) ⟨b, own2, part⟩
    (by have := h.small; dsimp only; omega), h.frame, fun some => ?_, ?_⟩
  · rcases List.mem_cons.mp own with rfl | own
    · exact (mem.work.away _ (by simp [scriptBlocks_some some])).mono_right part
    · have apart := mem.work.apart
      rw [scriptBlocks_some some, List.singleton_append] at apart
      exact ((List.pairwise_cons.mp apart).1 b own).mono_right part
  · exact (mem.trail.keeps.argument (value.symm ▸ h.own)
      (.single (value.symm ▸ h.frame.reads))).trans h.bytes

/-- The fields are stored after the block has its bytes. -/
theorem DeleteMemory.published
    (h : DeleteMemory H S base start ((a, c) :: mine) news k g sp fs back script cur m2)
    (frame : StackFrame S 4112 192 sp) (keep : Changes (spots sp os) m2 m4)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 4112).toNat + o.2 ≤ 4304)
    (off : ∀ r ∈ os, ∀ i : Fin 16, r.2 ≤ (16#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (off2 : ∀ r ∈ os, ∀ i : Fin 72, r.2 ≤ (120#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (off3 : ∀ r ∈ os, ∀ i : Fin 8, r.2 ≤ (72#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (bytes : ShaReply.argument m2 a (word out.length) = out) (le : out.length ≤ c)
    (some : 28 < c) (small : c < 2 ^ 31) (ptr : readLE m4 (sp + 80#64) 8 = a)
    (room : readLE m4 (sp + 88#64) 4 = word c)
    (size : readLE m4 (sp + 108#64) 4 = word (out.length + 29)) :
    DeleteMemory H S base start ((a, c) :: mine) news k g sp fs back script cur m4 ∧
      HeapScript m4 (sp + 80#64) a c out := by
  refine ⟨h.stores frame keep fit off off2 off3, .inr ⟨some, ?_, ptr, ?_, le, small⟩, ?_⟩
  · rwa [BitVec.add_assoc]
  · rwa [BitVec.add_assoc]
  · refine (keep.argument ?_).trans bytes
    rw [Counts.value (by omega)]
    refine Clear.apart (r := (a, out.length)) fun r mem => ?_
    exact (((h.work.away _ List.mem_cons_self).mono (.head le)).mono_right
      ((deleteFrame sp fit r mem).trans frame.inside)).symm

/-- The same after the inline bytes were copied to the first block. -/
theorem DeleteMemory.moved
    (h : DeleteMemory H S base start ((a, c) :: mine) news k g sp fs back script cur m2)
    (known : (a, c) ∈ news) (frame : StackFrame S 4112 192 sp)
    (copied : PieceCopy m2 m3 a (sp + 80#64) out.length fun _ => True)
    (keep : Changes (spots sp os) m3 m4)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 4112).toNat + o.2 ≤ 4304)
    (off : ∀ r ∈ os, ∀ i : Fin 16, r.2 ≤ (16#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (off2 : ∀ r ∈ os, ∀ i : Fin 72, r.2 ≤ (120#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (off3 : ∀ r ∈ os, ∀ i : Fin 8, r.2 ≤ (72#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (bytes : ShaReply.argument m2 (sp + 80#64) (word out.length) = out) (le : out.length ≤ c)
    (some : 28 < c) (small : c < 2 ^ 31) (ptr : readLE m4 (sp + 80#64) 8 = a)
    (room : readLE m4 (sp + 88#64) 4 = word c)
    (size : readLE m4 (sp + 108#64) 4 = word (out.length + 29)) :
    DeleteMemory H S base start ((a, c) :: mine) news k g sp fs back script cur m4 ∧
      HeapScript m4 (sp + 80#64) a c out :=
  (h.touch frame copied.changes fun r mem => .inr (.inr ⟨(a, c), by simp, known,
    List.mem_singleton.mp mem ▸ .head le⟩)).published frame keep fit off off2 off3
      ((copied.argument (by omega)).trans bytes) le some small ptr room size

/-- A slot of the frame survives a storage call. -/
theorem DeleteMemory.slot
    (h : DeleteMemory H S base start mine news k g sp fs back script cur m)
    (frame : StackFrame S 4112 192 sp) {rs : List (Word × Nat)} (keep : H.Keeps rs m m2)
    (gap : ∀ r ∈ rs, r = callRange sp ∨ Apart r S) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 4112).toNat + n ≤ 4304)
    (clear : ∀ i : Fin n, 4096 ≤ (o + BitVec.ofNat 64 i.val - 18446744073709547512#64).toNat) :
    H.Owned m (sp + o) n ∧ Clear rs (sp + o) n ∧ readLE m2 (sp + o) n = readLE m (sp + o) n := by
  have part := frame.slot o n fit
  have own : H.Owned m (sp + o) n := h.work.owned (r := (sp + o, n)) ⟨S, by simp, part⟩
  have away : Clear rs (sp + o) n := by
    intro r mem
    rcases gap r mem with rfl | gap
    · exact DisjointRead.atOffsets (dst := 18446744073709547512#64) sp clear
    · exact (gap.mono_right part).reads
  exact ⟨own, away, keep.read own away⟩

end BtcLean.Impl.ISA.X86.CheckSig
