import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.X86.CheckSigFrame
import BtcLean.Impl.ISA.X86.CountTests

/-!
  # The script copy loop of x86-64 EvalChecksig

  The loop at +488 copies the script code one byte at a time. RSI is the
  source, RAX the destination, RDX the index and RDI the length.

  Checked claims:
  * The loop copies the whole script code and leaves at +504.
  * It changes no other byte and no live register.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {fs data slot : Word} {n i : Nat} {s : State}

/-- The registers of one loop iteration. -/
private structure Loop (r : Nat → Word) (slot data : Word) (n i : Nat) : Prop where
  source : r 6 = data
  dest : r 0 = slot
  index : r 2 = word i
  length : r 7 = word n

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- One iteration copies one byte and tests for the end. -/
private theorem copyStep (code : Linked p heap) (reg : Loop r slot data n i) (lt : i < n)
    (small : n < 2 ^ 32) (read : UserSpan p.readable data n)
    (write : UserSpan p.writable slot n) :
    CheckedArrives p ⟨here + 488, r, f, heap, fs⟩ (fun t =>
      t.pc = (if i + 1 = n then here + 504 else here + 488) ∧ t.fsBase = fs ∧
      (∃ v : Word, v.truncate 8 = heap (data + word i) ∧
        t.mem = storeLE 1 heap (slot + word i) v) ∧
      Loop t.regs slot data n (i + 1) ∧ ∀ j ∈ 4 :: calleeSaved, t.regs j = r j) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨source, dest, index, length⟩ := reg
  have next : word i + 1#64 = word (i + 1) := Counts.add i 1
  x86_block code
  simp only [source, dest, index, BitVec.zero_add, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  refine ⟨read.field i 1 (by omega), store_next code ex (write.field i 1 (by omega))
    fun code => ?_⟩
  x86_block code
  x86_norm [index, length, next]
  rw [Counts.same (by omega) (by omega)]
  have pc : (if (!decide (n = i + 1)) = true then coreAMD64EvalCheckSigBase + 488#64
      else coreAMD64EvalCheckSigBase + 504#64) =
      if i + 1 = n then here + 504 else here + 488 := by
    by_cases h : i + 1 = n
    · simp [h]
    · simp [h, Ne.symm h]
  rw [pc]
  have user : (if i + 1 = n then here + 504 else here + 488).toNat < 2 ^ 47 := by
    split <;> decide
  exact ⟨user, _, .refl, rfl, rfl, ⟨_, byte_low _, rfl⟩, ⟨source, dest, rfl, length⟩,
    by simp [calleeSaved, put_apply]⟩

/-- From a nonempty range the loop reaches +504 with a complete copy. -/
theorem copyLoop (code : Linked p m) (source : r 6 = data) (dest : r 0 = slot) (index : r 2 = 0)
    (length : r 7 = word n) (pos : 0 < n) (small : n < 2 ^ 32)
    (read : UserSpan p.readable data n) (write : UserSpan p.writable slot n)
    (apart : DisjointRead slot n data n) :
    CheckedArrives p ⟨here + 488, r, f, m, fs⟩ (fun t => t.pc = here + 504 ∧ t.fsBase = fs ∧
      ByteCopy m t.mem slot data n n ∧ ∀ j ∈ 4 :: calleeSaved, t.regs j = r j) := by
  suffices ∀ i ≤ n, ∃ t, CheckedTrace p ⟨here + 488, r, f, m, fs⟩ t ∧
      t.pc = (if i = n then here + 504 else here + 488) ∧ t.fsBase = fs ∧
      ByteCopy m t.mem slot data n i ∧ Loop t.regs slot data n i ∧
      ∀ j ∈ 4 :: calleeSaved, t.regs j = r j by
    obtain ⟨t, path, pc, tls, copied, -, kept⟩ := this n le_rfl
    exact ⟨by dsimp only; decide, t, path, pc.trans (ite_eq_left rfl), tls, copied, kept⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, rfl, .start, ⟨source, dest, index, length⟩,
      fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, f', heap, fs'⟩, path, pc, tls, copied, reg, kept⟩ := ih (by omega)
    obtain rfl : c = here + 488 := pc.trans (ite_eq_right (by omega))
    obtain rfl : fs' = fs := tls
    obtain ⟨-, t, step, pc', tls', ⟨v, value, mem⟩, reg', kept'⟩ :=
      copyStep (fs := fs') (f := f') (code.changes copied.changes fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact write) reg (by omega) small read write
    refine ⟨t, path.trans step, pc', tls', ?_, reg', fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart v value

end BtcLean.Impl.ISA.X86.CheckSig
