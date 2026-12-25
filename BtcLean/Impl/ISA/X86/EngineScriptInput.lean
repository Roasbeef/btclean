import BtcLean.Impl.ISA.X86.EngineParseInvalid
import BtcLean.Impl.ISA.X86.EnginePushDecline

/-!
  # Any script as an input of the x86-64 constructor

  Checked claims:
  * A script in a valid Go slice is an input for the parser, whether its pushes are complete or
    not.
  * It is also an input for the scan that looks for other opcodes than pushes.
  * If the output script has not the P2SH form, then the test for this form fails.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (OutsideTables word)

variable {p : Permissions} {live : Word → Prop} {m : Memory} {sp g data cap : Word}
  {bytes : List UInt8} {r : Nat → Word}

/-- A script that the caller passes to NewEngine. It can be too long, and a push can be
incomplete. -/
structure ScriptInput (p : Permissions) (live : Word → Prop) (m : Memory) (sp g data cap : Word)
    (bytes : List UInt8) : Prop where
  /-- The parser may read the script and the tables. -/
  access : Parse.CompleteAccess p (child sp) g data bytes
  /-- The script and the tables are outside the frame of the constructor. -/
  outside : OutsideTables sp 296 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The runtime protects the script. -/
  backing : Span live data bytes.length
  /-- The bytes of the script. -/
  contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec
  /-- They fit the capacity of the slice. -/
  fits : bytes.length ≤ cap.toNat
  /-- The capacity is a nonnegative Go integer. -/
  limit : cap.toNat < 2 ^ 63
  /-- The offsets in the script fit 32 bits. -/
  small : bytes.length < 2 ^ 31

namespace ScriptInput

variable (h : ScriptInput p live m sp g data cap bytes)
include h

/-- A script with complete pushes. -/
theorem parsed (valid : Spend.Parses bytes) : ParseInput p live m sp g data cap bytes :=
  ⟨h.access, h.outside, h.backing, h.contents, h.fits, h.limit, valid⟩

/-- A script with an incomplete push. -/
theorem broken (invalid : ¬Spend.Parses bytes) : InvalidInput p live m sp g data cap bytes :=
  ⟨h.access, h.outside, h.backing, h.contents, h.fits, h.limit, invalid⟩

/-- The input of the scan for other opcodes than pushes. -/
theorem scanned (image : ParserImage p live m sp g) (push : PushImage p live m sp)
    (free : StackClearAt true live sp) : PushInput p live m sp g data cap bytes :=
  ⟨pushAccess h.access image push free, h.outside, h.backing, h.contents, h.small, h.fits,
    h.limit⟩

end ScriptInput

/-- The test for the P2SH form fails, or NewEngine skips it. -/
theorem ScriptInput.outsideHash (h : ScriptInput p live m sp g (r 0) cap bytes)
    (size : r 3 = word bytes.length)
    (skip : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = false ∨
      Script.isPayToScriptHash bytes = false) : OutsideHash p live m sp r := by
  intro enabled candidate
  have small := h.small
  have len : bytes.length = 23 := by
    have eq := congrArg BitVec.toNat (size.symm.trans candidate)
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bytes.length < 2 ^ 64)] at eq
    exact eq
  have access := (h.access.lookup 0 (by omega)).2.2.1
  have backing := h.backing
  have away := h.outside.1
  rw [len] at access backing away
  exact ⟨access, backing, away, (RV64.Verify.P2SH.matches_of_bytes h.contents len).trans
    (skip.resolve_left (by rw [enabled]; decide))⟩

end BtcLean.Impl.ISA.X86.NewEngine
