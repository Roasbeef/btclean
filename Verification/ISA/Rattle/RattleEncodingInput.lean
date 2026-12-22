import RattleEncodingNil
import RattleEncodingConsensus
import BtcLean.Impl.ISA.X86.ExecuteEncodingCheck

/-!
  # Calling the signature checker with a measured slice

  The method takes a nonempty signature with its final hash type
  removed from the length register. Both stores must miss the receiver
  and live input. The first CMP replaces the incoming arithmetic flags.

  Checked claims:
  * The original caller trace and arbitrary initial processor flags
    both reach the same state in six cycles.
  * Both spills preserve the measured input, the consensus word,
    the executable image and the saved caller link.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}
variable {flags : BtcLean.Script.Flags} {sig : List UInt8}
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (EncodingReturned)

/-- The mapped code, live Go arguments and frame permissions at the
entry of the linked signature checker. -/
structure EncodingInput (p : RV64.Permissions) (s : State) (sp : Word)
    (flags : BtcLean.Script.Flags) (sig : List UInt8) : Prop where
  /-- The full linked method is mapped at the pinned address. -/
  mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding s.mem
  /-- The method's bytes can be fetched. -/
  ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
    btcdAMD64CheckSignatureEncoding.size
  /-- The state starts at byte zero of the method. -/
  pc : s.pc = btcdAMD64CheckSignatureEncodingBase
  /-- RSP points to the caller's saved return address. -/
  top : s.regs 4 = sp + 48
  /-- The stack frame is readable. -/
  read : UserSpan p.readable sp 72
  /-- The stack frame is writable. -/
  write : UserSpan p.writable sp 72
  /-- All stack slots lie on eight-byte boundaries. -/
  aligned : sp.toNat % 8 = 0
  /-- The goroutine's guard word is readable. -/
  guard : UserSpan p.readable (s.regs 14 + 16) 8
  /-- The guard word is aligned. -/
  slot : (s.regs 14 + 16).toNat % 8 = 0
  /-- The ordinary frame fits without growing the goroutine's stack. -/
  room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat
  /-- The receiver's flags are readable. -/
  receiver : UserSpan p.readable (s.regs 0) 4
  /-- The flag word is aligned. -/
  wordAligned : (s.regs 0).toNat % 4 = 0
  /-- The receiver contains the linked consensus word. -/
  loaded : readLE s.mem (s.regs 0) 4 = Spend.btcdFlagArgument flags
  /-- The spills cannot overwrite that word. -/
  apart : DisjointRead sp 72 (s.regs 0) 4
  /-- The full input, including the saved hash type, is present. -/
  bytes : Eval.Strict.Bytes p s.mem (s.regs 3) sig
  /-- The spills cannot overwrite the input. -/
  gap : DisjointRead sp 72 (s.regs 3) sig.length
  /-- The hash-type byte exists. -/
  nonempty : 0 < sig.length
  /-- The checker sees the length excluding the final byte. -/
  size : s.regs 1 = word sig.dropLast.length
  /-- The Go slice length is representable as a nonnegative int. -/
  small : sig.dropLast.length < 2 ^ 63
  /-- The saved return address is a canonical user address. -/
  user : (readLE s.mem (sp + 48) 8).toNat < 2 ^ 47

/-- Six real entry instructions reach the same exact state for every
incoming arithmetic flag assignment, including the actual caller's. -/
theorem EncodingInput.enter (h : EncodingInput p s sp flags sig) :
    CheckedTrace p s (encodingStartState s sp) ∧
    Segment p { s with flags := .unknown }
      (fun k t => k = 6 ∧ t = encodingStartState s sp) := by
  obtain ⟨_, _, _, path, _, _, rfl⟩ := signature_entry h.mapped h.ex h.pc h.top h.write
    h.aligned h.guard h.slot h.room
  exact ⟨path, signature_entry (s := { s with flags := .unknown }) h.mapped h.ex h.pc h.top
    h.write h.aligned h.guard h.slot h.room⟩

/-- The stack stores are separated from the method's protected text. -/
theorem EncodingInput.code (h : EncodingInput p s sp flags sig) :
    Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding
      (encodingWrites s.mem sp s.regs) :=
  Eval.preserve h.enter.1 h.mapped h.ex

/-- The caller's complete measured slice survives both stores unchanged. -/
theorem EncodingInput.payload (h : EncodingInput p s sp flags sig) :
    Eval.Strict.Bytes p (encodingWrites s.mem sp s.regs) (s.regs 3) sig :=
  (h.bytes.after _ (h.gap.storeField 40 8 (by decide))).after _
    (h.gap.storeField 64 8 (by decide))

/-- The receiver still holds the original consensus flags after the two spills. -/
theorem EncodingInput.word (h : EncodingInput p s sp flags sig) :
    readLE (encodingWrites s.mem sp s.regs) (s.regs 0) 4 = Spend.btcdFlagArgument flags := by
  erw [encodingWrites, (h.apart.storeField 64 8 (by decide)).read_store,
    (h.apart.storeField 40 8 (by decide)).read_store, h.loaded]

/-- The return address slot retains the caller's link through both stores. -/
theorem encoding_link :
    readLE (encodingWrites s.mem sp s.regs) (sp + 48) 8 = readLE s.mem (sp + 48) 8 := by
  simp (disch := decide) only [encodingWrites, DisjointRead.read_field]

/-- The frame pointer slot contains exactly the caller's original RBP. -/
theorem encoding_bp :
    readLE (encodingWrites s.mem sp s.regs) (sp + 40) 8 = s.regs 5 := by
  simp (disch := decide) only [encodingWrites, DisjointRead.read_field, Scan.read_eight]

#assert_axioms EncodingInput.enter
#assert_axioms EncodingInput.code
#assert_axioms EncodingInput.payload
#assert_axioms EncodingInput.word
#assert_axioms encoding_link
#assert_axioms encoding_bp

end BtcLean.Impl.ISA.X86.Rattle
