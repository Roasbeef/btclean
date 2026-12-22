import BtcLean.Impl.ISA.RV64.EngineWitnessEqualRetained

/-!
  # The Boolean stack item at the RV64 OP_EQUALVERIFY continuation

  Checked claims:
  * Each selected caller reaches the actual opcodeEqual return
    with the original signature and key below a third item.
  * A match yields a one-byte true slice backed by the new object.
    A mismatch yields a nil slice without that allocator call.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- The wrapper receives the comparison bit decoded on the original
caller, and both the execution and all three live items are exposed. -/
structure PlacedEqual (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (v s out : State) : Prop where
  /-- The real comparison produces the bit in x10. -/
  seen : Compared h key v s
  /-- The chosen branch and actual handler return share one intermediate state. -/
  path : ∃ t, ReadyEqual s t ∧ EqualStored s t out
  /-- All caller-protected data survive the checked comparison. -/
  kept : Core.Heap.Preserved live old 296 v.mem out.mem
  /-- The wrapper sees the same opcode record, engine and saved links. -/
  saved : readLE out.mem (verifySP + 56) 8 = record btcdRV64OpcodesBase 136 ∧
    readLE out.mem (verifySP + 88) 8 = window 0 ∧
    readLE out.mem verifySP 8 = btcdRV64DispatchOpcodeBase + 1632 ∧
    readLE out.mem (dispatchBase old) 8 = readLE v.mem (dispatchBase old) 8
  /-- The main stack contains exactly three items. -/
  main : SliceAt out.mem (window 0 + 288) (window 2) 3 1003
  /-- The original signature retains its first slot and live data. -/
  first : PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature out.mem
  /-- The public key retains its second slot and live data. -/
  second : PushItem permissions live m old (window 2) 0xc000 1
    signature.byteSize sig.length key out.mem
  /-- The comparison bit supplies both the length and the capacity. -/
  result : SliceAt out.mem (StackPush.slot (window 2) 2)
    (truePointer (s.regs 10)) (s.regs 10) (s.regs 10)
  /-- The matching branch stores one in the newly allocated byte. -/
  value : s.regs 10 = 1 → out.mem (window 6) = 1

/-- The slot and bytes describing each result follow from the actual
old stack and the checked push and return. -/
theorem Compared.placeFrom {init : Nat → Word} (seen : Compared h key v s)
    (call : EqualCallFrom m init sig h signature key w v)
    (code : EqualCode v.mem) (setup : Setup permissions live old m) :
    ∃ out, PlacedEqual m sig h signature key v s out := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _, _, _, items, _⟩ := call
  have head := entry.2.2.header
  have held := entry.2.2.kept
  obtain ⟨t, ready⟩ := seen.ready code
  obtain ⟨out, stored⟩ := ready.place seen code (setup.after held) head
  have kept := seen.kept.trans (stored.kept ready)
  have both := stored.slots ready seen
  have main := StackPush.fields (d := 2) (slots := 1003) (ready.head seen head)
    (separate (by decide) (by decide) (by decide)) (truePointer (s.regs 10))
    (s.regs 10) (s.regs 10)
  rw [← stored.2.2.2.2.2.2] at main
  exact ⟨out, seen, ⟨t, ready, stored⟩, kept, stored.links ready seen, main.1,
    items.1.first.keep both (by decide) (held.trans kept),
    items.1.second.keep both (by decide) (held.trans kept), main.2, stored.one ready⟩

/-- The clear-flags path pushes the comparison result and returns. -/
theorem Compared.place (seen : Compared h key v s)
    (call : EqualCall m i sig h signature key w v)
    (code : EqualCode v.mem) (setup : Setup permissions live old m) :
    ∃ out, PlacedEqual m sig h signature key v s out :=
  Compared.placeFrom seen call code setup

/-- All admitted hash responses reach the comparison's Boolean push
and the linked return to the wrapper at +54. -/
def EqualPlacedIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  EqualThroughIn m i sig h signature key fun v =>
    ∃ s out, PlacedEqual m sig h signature key v s out

/-- The same checkpoint in the original zero-filled caller. -/
def EqualPlaced (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  EqualPlacedIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The actual handler returns a nil error after pushing a true byte
exactly on a digest match and a nil slice otherwise. -/
theorem equalPlacedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    EqualPlacedIn initial i sig h signature key := by
  apply EqualThroughIn.continueWith (equalComparedIn valid fit unlock size ok)
  rintro w v call code _ ⟨s, seen⟩
  exact ⟨s, seen.place call code (DigestLayout.setupIn ok).1⟩

/-- The original caller specializes this path to its initial memory. -/
theorem equalPlaced (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualPlaced i count sig h signature key :=
  equalPlacedIn valid fit unlock size (stock valid fit unlock size)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
