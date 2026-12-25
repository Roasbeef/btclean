import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.X86.InterpreterMultiSigsCode

/-!
  # The copy of the script code in CHECKMULTISIG on x86-64

  The loop at +16176 copies one byte at a time. RCX is the source, RSI the
  destination, RAX the index and RDI the length.

  Checked claims:
  * The loop copies the whole script code and changes no other byte.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {fs sp slot data : Word} {r : Nat → Word} {f : Flags}
  {n i : Nat}

/-- The registers of one iteration. -/
private structure Loop (r : Nat → Word) (slot data : Word) (n i : Nat) : Prop where
  source : r 1 = data
  dest : r 6 = slot
  index : r 0 = word i
  length : r 7 = word n

/-- One iteration copies one byte and tests for the end. -/
private theorem copyStep (linked : Linked p heap) (reg : Loop r slot data n i) (lt : i < n)
    (small : n < 2 ^ 32) (read : UserSpan p.readable data n) (write : UserSpan p.writable slot n) :
    CheckedArrives p ⟨evalEntry + 16176, r, f, heap, fs⟩ (fun t =>
      t.pc = (if i + 1 = n then evalEntry + 16192 else evalEntry + 16176) ∧ t.fsBase = fs ∧
      (∃ v : Word, v.truncate 8 = heap (data + word i) ∧
        t.mem = storeLE 1 heap (slot + word i) v) ∧
      Loop t.regs slot data n (i + 1) ∧ ∀ j ∉ [0, 2], t.regs j = r j) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨source, dest, index, length⟩ := reg
  have next : word i + 1#64 = word (i + 1) := Counts.add i 1
  rw [show evalEntry + 16176 = Part.body.base + 332 by decide]
  x86_block linked
  simp only [source, dest, index, BitVec.zero_add, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  refine ⟨read.field i 1 (by omega), store_next linked ex (write.field i 1 (by omega))
    fun linked => ?_⟩
  x86_block linked
  x86_norm [index, length, next]
  rw [Counts.same (by omega) (by omega)]
  have pc : (if (!decide (n = i + 1)) = true then Part.body.base + 332#64
      else Part.body.base + 348#64) =
      if i + 1 = n then evalEntry + 16192 else evalEntry + 16176 := by
    by_cases h : i + 1 = n
    · simp only [h, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
      decide
    · simp only [h, Ne.symm h, ↓reduceIte, decide_false, Bool.not_false]
      decide
  rw [pc]
  have user : (if i + 1 = n then evalEntry + 16192 else evalEntry + 16176).toNat < 2 ^ 47 := by
    split <;> decide
  refine ⟨user, _, .refl, rfl, rfl, ⟨_, ?_, rfl⟩, ⟨source, dest, rfl, length⟩, fun j out => ?_⟩
  · rw [Btcd.RiscV.readByte]
    simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    simp [put_apply, out.1, out.2]

/-- From a nonempty range the loop ends with a complete copy. -/
theorem copyLoop (linked : Linked p m) (source : r 1 = data) (dest : r 6 = slot) (index : r 0 = 0)
    (length : r 7 = word n) (pos : 0 < n) (small : n < 2 ^ 32)
    (read : UserSpan p.readable data n) (write : UserSpan p.writable slot n)
    (apart : DisjointRead slot n data n) :
    CheckedArrives p ⟨evalEntry + 16176, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 16192 ∧
      t.fsBase = fs ∧ ByteCopy m t.mem slot data n n ∧ ∀ j ∉ [0, 2], t.regs j = r j) := by
  suffices ∀ i ≤ n, ∃ t, CheckedTrace p ⟨evalEntry + 16176, r, f, m, fs⟩ t ∧
      t.pc = (if i = n then evalEntry + 16192 else evalEntry + 16176) ∧ t.fsBase = fs ∧
      ByteCopy m t.mem slot data n i ∧ Loop t.regs slot data n i ∧
      ∀ j ∉ [0, 2], t.regs j = r j by
    obtain ⟨t, path, pc, tls, copied, -, kept⟩ := this n le_rfl
    exact ⟨by dsimp only; decide, t, path, pc.trans (ite_eq_left rfl), tls, copied, kept⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, rfl, .start, ⟨source, dest, index, length⟩,
      fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, f', heap, fs'⟩, path, pc, tls, copied, reg, kept⟩ := ih (by omega)
    obtain rfl : c = evalEntry + 16176 := pc.trans (ite_eq_right (by omega))
    obtain rfl : fs' = fs := tls
    obtain ⟨-, t, step, pc', tls', ⟨v, value, mem⟩, reg', kept'⟩ :=
      copyStep (fs := fs') (f := f') (linked.changes copied.changes fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact write) reg (by omega) small read write
    refine ⟨t, path.trans step, pc', tls', ?_, reg', fun j out => (kept' j out).trans (kept j out)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart v value

end BtcLean.Impl.ISA.X86.Interpreter.Multi
