import BtcLean.Impl.ISA.RV64.EngineWitnessFindHeader

/-!
  # Reading comparison bytes at the actual RV64 scan cursor

  Checked claims:
  * A fitting pattern selects the linked runtime comparison and
    only reads bytes within the given script and pattern.
  * The returned bit is one exactly at the hash push when the
    complete signature equals the commitment.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

/-- The real Go byte comparison returns one exactly for the
independent Script match. Both input buffers and all saved words
are unchanged through this linked return. -/
theorem FindView.compare (view : FindView h bytes s.mem)
    (pc : s.pc = btcdRV64FindAndDeleteBase + 252)
    (caller : s.regs 2 = findSP ∧ s.regs 27 = 0x6000)
    (width : s.regs 5 = word (Script.pushEncoding bytes).length)
    (index : s.regs 7 = word idx) (cursor : idx ∈ [0, 1, 2, 23, 24, 25])
    (fit : idx + (Script.pushEncoding bytes).length ≤ 25) :
    ∃ u, CheckedTrace permissions s u ∧ u.pc = btcdRV64FindAndDeleteBase + 292 ∧
      u.regs 2 = findSP ∧ u.regs 27 = 0x6000 ∧ u.mem = s.mem ∧
      (u.regs 10 = 0 ∨ u.regs 10 = 1) ∧ (u.regs 10 = 1 ↔ idx = 2 ∧ bytes = h) := by
  have pos : 0 < (Script.pushEncoding bytes).length := by
    rw [signaturePush_length view.limit]
    split_ifs <;> omega
  have code := view.code 4 rfl
  have jump := view.equal.compareJump
  obtain ⟨t, path, target, link, top, g, src, ptr, n, same⟩ :=
    findCompare code.1 code.2.1 jump.1 jump.2.1 (readable (by decide)) (by decide)
      caller.1 width index view.slots.2.2.1 view.slots.2.2.2.2.1
      view.slots.2.2.2.2.2.1 pos fit
  rw [← pc] at path
  have diff : 0x9000 + word idx ≠ patternPtr := by
    have separated : ∀ i : Fin 25, 0x9000 + word i.val ≠ patternPtr := by decide +kernel
    exact separated ⟨idx, by omega⟩
  have read : Span permissions.readable 0x9000 25 := readable (by decide)
  have pattern : Span permissions.readable patternPtr 25 := readable (by decide)
  have rhs : Span permissions.readable patternPtr (Script.pushEncoding bytes).length := by
    simpa using pattern.field 0 (Script.pushEncoding bytes).length (by omega)
  have image := view.equal.compare
  obtain ⟨pre, u, steps, _, ret, back, stack, thread, mem, flag, eq⟩ :=
    smallMemEqual (m := t.mem) (by rw [same]; exact image.1) image.2.1 pos
      (by omega) (read.field idx _ fit) rhs diff src ptr n (by rw [link]; decide)
  rw [← target] at steps
  rw [same] at eq
  refine ⟨u, path.trans (steps.tail ret), back.trans link, stack.trans top,
    thread.trans (g.trans caller.2), mem.trans same, flag, eq.trans ?_⟩
  rw [← view.matchesAt cursor, PatternAt, and_iff_right fit]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
