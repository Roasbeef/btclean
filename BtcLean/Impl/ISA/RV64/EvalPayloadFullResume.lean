import BtcLean.Impl.ISA.RV64.EvalPayloadFullResult

/-!
  # Computing the RV64 stack depth after a relocation

  The insertion helper restores the interpreter's live registers
  before returning. The interpreter reloads the new vector bounds
  and computes its size using the reciprocal from the linked image.

  Checked claims:
  * The actual return address leads to the same depth test as an
    in-place push, with the new depth in the count register.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Full

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)
open Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp guard canary old array buf ptr a : Word} {m heap out : Memory}
  {s t u v : State} {r regs rs : Nat → Word} {d n k cap : Nat} {bytes : List UInt8}
  {op : UInt8} {token : Script.Token} {tail rest : List UInt8}

/-- The return block reads the relocated header and both alternate
stack cursors. It obtains the prior depth plus one, including 1001. -/
theorem countAfter (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (head : Output.Header m (r 9) array (array + word (24 * (d + 1)))
      (array + word (24 * (2 * d))))
    (alt : readLE m (r 2 + 336) 8 = 0) (last : readLE m (r 2 + 344) 8 = 0)
    (size : d ≤ 1000) (held : Held r regs) :
    CheckedArrives p ⟨base + 1376, regs, m⟩ (Spare.Ready base d r m) := by
  rv_window mapped ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, held 2 (by decide), held 9 (by decide)]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    ⟨sa, by simpa using stack.field 0 8 (by decide)⟩, read,
    Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [head.1, head.2.1, alt, last, StackMove.inverse inv, Eval.count array (by omega)]
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- The return restores the caller's loop registers before the
interpreter computes the new count and resets the active sentinel. -/
theorem Layout.resume (env : Layout p live m base guard canary r old buf d cap bytes)
    (site : Called base r regs old d)
    (calls : Calls p live response base fn (r 2) old array buf ptr d bytes.length
      ⟨base + -0x4b752, regs, m⟩ t)
    (grown : StackCopy.Grown live regs (r 2 + -112) old array ptr d m bytes t) :
    ∃ u, CheckedTrace p t u ∧ Spare.Ready base d r u.mem u ∧
      Result live r old array buf ptr d cap bytes m u.mem := by
  have result := env.result site grown
  have image := calls.mapped env.image env.exec env.code
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨link, ⟨_, sp, gp, tp, _, stack, obj, err, _, st, ver, index, _, _, _, stop⟩, _⟩ :=
    grown
  dsimp only at link sp gp tp stack obj err st ver index stop
  rw [site.1] at link
  subst pc
  have held : Held r rs := by
    intro j hj
    refine Eq.trans ?_ (site.2.2.2.2 j hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  obtain ⟨inverse, read⟩ := env.inverse result.kept
  obtain ⟨u, trace, ready⟩ := countAfter image env.exec env.access env.aligned
    env.growth.stackVec.2.1 env.growth.stackVec.2.2.2.1 inverse read result.stack
    ((result.frame 336 8 (by decide)).trans env.alt)
    ((result.frame 344 8 (by decide)).trans env.last) env.growth.depth.2 held
  have same : u.mem = heap := ready.2.2.2.2.2.2.2
  exact ⟨u, trace, same.symm ▸ ready, same.symm ▸ result⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Full
