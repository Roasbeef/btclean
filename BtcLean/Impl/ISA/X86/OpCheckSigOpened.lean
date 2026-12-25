import BtcLean.Impl.ISA.Spend.BodyMoved
import BtcLean.Impl.ISA.X86.OpCheckSigGiven
import BtcLean.Impl.ISA.X86.OpCheckSigInEngine

/-!
  # The inputs of the x86-64 CHECKSIG opcode inside the engine

  Checked claims:
  * The arguments of NewEngine give the opcode all its inputs. The engine holds
    the same transaction.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend.TxRead
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

/-- The locking script is the second one of the pair, and the engine has not
run any OP_CODESEPARATOR. -/
def cursor (pair : Word) (r : Nat → Word) : Cursor := ⟨pair, 2, 1, r 0, (r 1).toNat, 0⟩

variable {p : Permissions} {H : GoHeap} {live : Word → Prop} {old pair main g : Word}
  {m heap : Memory} {r : Nat → Word} {depth index : Nat} {q : Args} {flags : Script.Flags}
  {script sig key : List UInt8}

/-- The opcode has all its inputs at every point where the engine still holds
the arguments of NewEngine. -/
theorem InEngine.given (h : InEngine p H depth live old q.vm pair main r m heap)
    (ask : Question p live old r m q flags script sig key index)
    (read : Span p.readable q.vm 440 ∧ Span p.readable pair 48) (lined : pair.toNat % 8 = 0) :
    Given p H (area old depth) heap q (cursor pair r) flags script sig key index ∧
      body heap (q.vm + 8) = body m (r 7) := by
  have o := h.opened
  have engine (off n : Nat) (fits : off + n ≤ 440) :
      Source p H (area old depth) heap (q.vm + word off) n :=
    spared_source (h.around.engine.field off n fits) (read.1.field off n fits)
  have byte (x : Word) (fixed : Fixed p live old x) : heap x = m x := h.same x fixed.2
  have record : (cursor pair r).record = pair + 24 := by
    change pair + word 1 * 24 = pair + 24
    rw [word]
    simp
  have moved : SameHeader heap (r 7) (q.vm + 8) := fun k => by
    refine (o.tx k).trans (Spans.keep byte ?_).symm
    exact ask.spans.header.field (8 * k.val) 8 (by have := k.isLt; omega)
  have there := ask.spans.kept byte
  have first := (engine 0 4 (by decide))
  rw [show q.vm + word 0 = q.vm from BitVec.add_zero q.vm] at first
  have same := moved.body.trans (ask.spans.body byte)
  refine ⟨?_, same⟩
  exact {
    keyAt := h.around.slice h.same ask.keyAt
    sigAt := h.around.slice h.same ask.sigAt
    flagsAt := ⟨first, by rw [o.flags, ask.mask]; rfl⟩
    short := ask.short
    scriptAt := {
      fields := engine 128 48 (by decide)
      table := by simpa [BitVec.add_assoc, cursor, word] using o.scripts
      place := by simpa [BitVec.add_assoc, cursor, word] using o.place
      span := by
        rw [record]
        exact spared_source (h.around.pair.field 24 24 (by decide)) (read.2.field 24 24 (by decide))
      slice := by
        rw [record]
        obtain ⟨l1, l2, l3⟩ := o.locking
        exact ⟨by simpa [cursor] using l1, l2.trans ask.scriptAt.size,
          l3.trans (by simp [cursor, word])⟩
      bytes :=
        have s := h.around.slice h.same ask.scriptAt
        ⟨Reads.source s.span, s.bytes⟩ }
    fits := ⟨⟨Nat.one_lt_two, by change 2 < 2 ^ 63; decide⟩, by
      rw [record, BitVec.toNat_add]
      change (pair.toNat + 24) % _ % 8 = 0
      omega, ask.scriptAt.room, Nat.zero_le _⟩
    small := ask.small
    parses := ask.parses
    legacy := ⟨engine 392 8 (by decide), o.legacy.1⟩
    untapped := ⟨engine 424 8 (by decide), o.legacy.2⟩
    tx := moved.spans (there.mono fun x fixed =>
      ⟨fixed.1, (h.around.one fixed.2).safe, (h.around.one fixed.2).away⟩)
      (engine 8 64 (by decide)).reads
    sized := moved.sized (ask.sized.kept byte ask.spans)
    indexAt := ⟨engine 72 8 (by decide), o.index.trans ask.indexAt⟩
    valid := by
      have eq := congrArg (fun b : TxBody => b.inputs.val.length) same
      simp only [Spend.TxRead.body_inputs] at eq
      rw [eq]
      exact ask.valid
    cache := ⟨engine 88 8 (by decide), o.cache.trans ask.nocache⟩
    cached := h.cached }

end BtcLean.Impl.ISA.X86.OpCheckSig
