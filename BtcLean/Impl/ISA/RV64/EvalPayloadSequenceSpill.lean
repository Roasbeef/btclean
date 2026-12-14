import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceLayout

/-!
  # Reusing two retired RV64 reader slots on an in-place push

  The operator new prologue stores s0 and the return address in the
  last 16 bytes of the previous 112-byte helper frame. The new payload
  must still lie outside the entire reserved frame. Only preservation
  of the two retired words changes at this call.

  Checked claims:
  * The same reached allocation supplies a spare insertion response
    and a fresh payload disjoint from the entire original live set.
  * Every live read outside the retired slots remains protected.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}


open BtcLean.Impl.ISA.SpendImages

/-- The two words immediately below sp may hold allocator spills. -/
def during (live : Word → Prop) (sp x : Word) : Prop :=
  live x ∧ 16 ≤ (x - (sp + -16)).toNat

/-- Outside the earlier reader frame no live span is lost. -/
theorem duringSpan (span : Span live a n) (gap : DisjointRead (sp + -112) 112 a n) :
    Span (during live sp) a n := by
  have short := gap.storeField 96 16 (by decide)
  rw [BitVec.add_assoc] at short
  exact ⟨span.1, fun i hi => ⟨span.2 i hi, short i hi⟩⟩

/-- The allocation may overwrite its two save slots. Its returned
storage must avoid all the caller's live bytes including those slots. -/
def SpareNew (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array : Word) (count n : Nat) (s : State) : Prop :=
  ∀ call, CheckedTrace p s call → call.pc = base + 0x20f6be →
    Text.Mapped call.pc coreRV64OperatorNew call.mem →
    TextAccess p call.pc coreRV64OperatorNew.size →
    call.regs 2 = sp → sp.toNat % 16 = 0 → call.regs 1 = base + 1214 →
    call.regs 10 = word n →
    ∃ t, response call = some t ∧
      GetOp.Resumes (withBuffer (during live sp) array (24 * count)) call t ∧
      Heap.Fresh (withBuffer live array (24 * count)) p.readable p.writable 0 0 (t.regs 10) n

/-- The narrowed live set suffices for the original checked spare push. -/
theorem SpareNew.request (alloc : SpareNew p live response base sp array count n s) :
    Spare.Runtime p (withBuffer (during live sp) array (24 * count)) response base sp n s := by
  intro call checked pc code access stack align link arg
  obtain ⟨t, reply, resume, fresh⟩ := alloc call checked pc code access stack align link arg
  exact ⟨t, reply, resume, StackItems.restrictFresh fresh fun _ hx => hx.imp_left And.left⟩

/-- The pointer installed by the checked call is disjoint from the
entire original live set, including the two temporary save slots. -/
theorem SpareNew.fresh (alloc : SpareNew p live response base sp array count n s)
    (aligned : sp.toNat % 16 = 0)
    (via : Spare.Via p (during live sp) response base fn sp array buf ptr count n s t) :
    Heap.Fresh (withBuffer live array (24 * count)) p.readable p.writable 0 0 ptr n := by
  obtain ⟨_, _, ⟨call, back, run, pc, code, ex, top, link, arg, reply, _, dest, _⟩, _⟩ := via
  obtain ⟨t, answered, _, fresh⟩ := alloc call run pc code ex top aligned link arg
  have same := Option.some.inj (answered.symm.trans reply)
  rw [same, dest] at fresh
  exact fresh

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
