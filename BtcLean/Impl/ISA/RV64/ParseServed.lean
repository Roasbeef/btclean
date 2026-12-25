import BtcLean.Impl.ISA.ProtectedInput
import BtcLean.Impl.ISA.RV64.ParseComplete
import BtcLean.Impl.ISA.RV64.ScriptHashReplace

/-!
  # A call to checkScriptParses from a Go frame on RV64

  btcd checks that a script parses before it adds the script to the engine.
  The caller holds a Go frame and passes the script as an input.

  Checked claims:
  * The opcode tables stay valid while the inputs are unchanged.
  * If the script parses, then every run returns nil.
  * It changes only the unused stack and the first bytes of the argument
    space.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {m heap : Memory}
  {r : Nat → Word} {data cap g link : Word} {bytes : List UInt8}

/-- The opcode tables among the inputs. -/
structure Tables (p : Permissions) (I : Word → Prop) (data : Word) (bytes : List UInt8)
    (m : Memory) : Prop where
  /-- The pointer to the table. -/
  slot : Span I btcdRV64Slot 8
  /-- The records. -/
  records : Span I btcdRV64OpcodesBase (256 * 32)
  /-- The flags of the success opcodes. -/
  hits : Span I btcdRV64SuccessBase 256
  /-- The tables hold the opcodes. -/
  live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- Each script byte selects a readable record. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]

/-- The tables stay when the inputs do. -/
theorem Tables.after (t : Tables p I data bytes m) (same : ∀ x, I x → heap x = m x) :
    Tables p I data bytes heap := by
  have input : Tokenizer.ProtectedInput I btcdRV64OpcodesBase btcdRV64OpcodesBase btcdRV64Slot
      btcdRV64OpcodesBase btcdRV64SuccessBase 0 :=
    ⟨front t.records (by decide), front t.records (by decide), t.slot, t.records, t.hits⟩
  exact { t with live := input.tables same t.live }

/-- More inputs. -/
theorem Tables.mono (t : Tables p I data bytes m) (wide : ∀ x, I x → J x) :
    Tables p J data bytes m :=
  { t with
    slot := t.slot.mono wide
    records := t.records.mono wide
    hits := t.hits.mono wide }

/-- The parser can work below Step's frame. -/
theorem parseAccess (f : GoFrame p H a g I m m) (deep : 328 ≤ a.depth) (slots : 296 ≤ a.top)
    (parser : Linked p I m (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses))
    (next : Linked p I m (btcdRV64NextBase, btcdRV64Next))
    (tables : Tables p I data bytes m) (barrier : Span I btcdRV64Barrier 4)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (script : Span I data bytes.length) :
    Parse.Readable p (a.sp - word 224) g data bytes := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have spill : Next.frame (a.sp - word 224) = a.sp - word 328 := by
    rw [Next.frame, word, word]
    bv_omega
  have big {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 224) 248 b k :=
    belowFrame f.held (span.mono f.off) (by omega) (by omega)
  have tiny {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 328) 8 b k :=
    belowFrame f.held (span.mono f.off) (by omega) (by omega)
  have aligned := f.aligned
  have write := f.held.low (k := 224) (n := 248) f.held.write (by omega) (by omega)
  have read := f.held.low (k := 224) (n := 248) f.held.read (by omega) (by omega)
  have link : (Next.frame (a.sp - word 224)).toNat % 8 = 0 := by
    rw [spill, base 328 (by omega)]
    omega
  refine ⟨⟨parser.1, big parser.2.1, read, write, by rw [base 224 (by omega)]; omega, next.1, ?_,
      ⟨link, ?_⟩, ⟨link, ?_⟩⟩, ⟨f.guard.1, f.guard.2.1⟩, big f.guard.2.2, ?_,
    ⟨big script, big tables.slot, big tables.records, big tables.hits⟩, ?_,
    (big next.2.1).storeField 112 88 (by decide), flag, big barrier, ?_, tables.lookup⟩ <;>
    rw [spill]
  · exact tiny next.2.1
  · exact f.held.low (k := 328) (n := 8) f.held.write deep (by omega)
  · exact f.held.low (k := 328) (n := 8) f.held.read deep (by omega)
  · exact tiny f.guard.2.2
  · exact ⟨tiny script, tiny tables.slot, tiny tables.records, tiny tables.hits⟩
  · exact tiny barrier

/-- The return of checkScriptParses for a script that parses. -/
structure Accepted (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (link : Word) (m : Memory) (t : State) : Prop where
  /-- The caller continues. -/
  pc : t.pc = link
  /-- Its stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The error is nil. -/
  nil : t.regs 10 = 0
  /-- The frame of the caller. -/
  frame : GoFrame p H a g I m t.mem
  /-- No heap is spent. -/
  grown : H.Grown 0 m t.mem
  /-- Memory outside the stack area is unchanged. -/
  outer : ∀ x, a.Off x → t.mem x = m x
  /-- The frame keeps its words above the arguments. -/
  slot : ∀ off, off = 0 ∨ 24 ≤ off → off + 8 ≤ a.top →
    readLE t.mem (a.sp + word off) 8 = readLE m (a.sp + word off) 8

/-- Every run of checkScriptParses on a script that parses returns nil. -/
theorem parseRun (f : GoFrame p H a g I m m) (deep : 328 ≤ a.depth) (slots : 296 ≤ a.top)
    (parser : Linked p I m (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses))
    (next : Linked p I m (btcdRV64NextBase, btcdRV64Next)) (tables : Tables p I data bytes m)
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (ret : r 1 = link) (even : link &&& ~~~1 = link) (stack : r 2 = a.sp) (thread : r 27 = g)
    (version : r 10 = 0) (arg : r 11 = data) (len : r 12 = word bytes.length) (more : r 13 = cap)
    (script : Span I data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (size : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap.toNat) (small : cap.toNat < 2 ^ 63)
    (valid : Spend.Parses bytes) :
    CheckedArrives p ⟨btcdRV64CheckScriptParsesBase, r, m⟩ (Accepted p H a g I link m) := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have down (k : Nat) : a.sp - word k + word k = a.sp := BitVec.sub_add_cancel _ _
  have access := parseAccess f deep slots parser next tables barrier.1 barrier.2.1 script
  obtain ⟨before, t, run, -, final, ⟨back, sp5, g5, nil, -⟩, outer, kept⟩ :=
    Parse.returns_complete (sp := a.sp - word 224) (r := r) (m := m) (bytes := bytes)
      (by rw [thread, arg]; exact access) parser.2.2 next.2.2 (stack.trans (down 224).symm)
      version len (by rw [ret]; exact even) (by
        rw [thread, base 224 (by omega)]
        have := f.bound
        omega) barrier.2.2 (fun i hi => by rw [arg]; exact contents i hi)
      tables.live size (by rw [more]; exact fits) (by rw [more]; exact small) valid
  have spill : Next.frame (a.sp - word 224) = a.sp - word 328 := by
    rw [Next.frame, word, word]
    bv_omega
  rw [spill] at kept
  have byte (x : Word) (away : a.Off x) : t.mem x = m x := by
    have at_ : Span a.Off x 1 := ⟨x.isLt, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using away⟩
    have same : readLE t.mem x 1 = readLE m x 1 :=
      kept _ _ (belowFrame f.held at_ (by omega) (by omega))
        (belowFrame f.held at_ (by omega) (by omega))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  obtain ⟨frame, grown⟩ := f.quiet (fun x mine => byte x (f.held.records x mine))
    fun x mem => byte x (f.off x mem)
  refine ⟨t, run.tail final, back.trans ret, sp5.trans (down 224), g5.trans thread, nil, frame,
    grown, byte, fun off above fits => ?_⟩
  rcases above with rfl | above
  · rw [show (224 : Word) = word 224 from rfl, down 224] at outer
    simpa [word] using outer
  have := (f.held.base f.held.read).1
  refine kept _ _ (fun i hi => ?_) fun i hi => ?_
  · rw [BitVec.toNat_sub, base 224 (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_sub, base 328 (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.ScriptHash
