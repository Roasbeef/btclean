import BtcLean.Impl.ISA.GrowImages
import BtcLean.Impl.ISA.LibraryOver
import BtcLean.Impl.ISA.SchnorrRule
import BtcLean.Impl.ISA.TagImages
import BtcLean.Impl.ISA.TapTag
import BtcLean.Impl.ISA.X86.GoServicesCalls

/-!
  # Replies to the library calls of a Taproot spend on x86-64

  The BIP340 package parses and verifies. This module adds simple functions with
  these entry points to the model of the Go runtime. A script path also compares
  two hashes, tweaks a key and compares two errors. TaggedHash looks up its tag,
  and a `bytes.Buffer` clears its new array and asks for a panic.

  Checked claims:
  * Other entry points get no reply here.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (tweaked)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The reply with a tweaked key. The key goes to the stack of the caller. -/
def tweakAt (s : State) : Option (Bool × List UInt8) → State
  | none => ret s 0 1 0 s.mem
  | some (odd, out) => ret s (bit odd) 0 0 (writeList s.mem (s.regs 4 + word 40) out)

/-- The value for a key in a table of tag hashes with one group, or zeros. -/
def tagAt (s : State) (group : Word) (key : List UInt8) : State :=
  let found := (List.range 8).find? fun j => (s.mem (group + word j)).toNat < 0x80 ∧
    ShaReply.argument s.mem (readLE s.mem (group + word (8 + 48 * j)) 8)
      (readLE s.mem (group + word (8 + 48 * j + 8)) 8) = key
  match found with
  | some j => ret s (group + word (8 + 48 * j + 16)) 1 0 s.mem
  | none => ret s btcdAMD64ZeroValue 0 0 s.mem

/-- The entry points with a reply. -/
def taprootEntries : List Word :=
  [btcdAMD64SchnorrParsePubKeyBase, btcdAMD64SchnorrSignatureParseBase,
    btcdAMD64SchnorrVerifyBase, btcdAMD64BytesCompareBase, btcdAMD64InterfaceEqualBase,
    btcdAMD64TaprootOutputKeyFromTweakBase, btcdAMD64MapAccess2FastStrBase,
    btcdAMD64MemClearBase, btcdAMD64GoRecoverBase]

/-- The replies. -/
def taprootReply (s : State) : Option State :=
  let arg (a n : Nat) := ShaReply.argument s.mem (s.regs a) (s.regs n)
  if s.pc = btcdAMD64SchnorrParsePubKeyBase then
    some (ret s 0 (bit (!Schnorr.keyParses (arg 0 3))) 0 s.mem)
  else if s.pc = btcdAMD64SchnorrSignatureParseBase then
    some (ret s (bit (!Schnorr.sigParses (arg 0 3))) 0 0 s.mem)
  else if s.pc = btcdAMD64SchnorrVerifyBase then
    some (ret s (bit (Secp256k1.Schnorr.verify (arg 0 3) (arg 9 10) (arg 7 6))) 0 0 s.mem)
  else if s.pc = btcdAMD64BytesCompareBase then
    some (ret s (bit (!Script.Taproot.bytesLe (arg 0 3) (arg 7 6))) 0 0 s.mem)
  else if s.pc = btcdAMD64InterfaceEqualBase then
    some (ret s (bit (s.regs 3 = s.regs 1)) 0 0 s.mem)
  else if s.pc = btcdAMD64TaprootOutputKeyFromTweakBase then
    some (tweakAt s (tweaked (arg 0 3) (ShaReply.argument s.mem (s.regs 4 + 8) 32)))
  else if s.pc = btcdAMD64MapAccess2FastStrBase then
    some (tagAt s (readLE s.mem (s.regs 3 + 16) 8) (arg 1 7))
  else if s.pc = btcdAMD64MemClearBase then
    some (ret s 0 0 0 (LegacyBuffer.clear s.mem (s.regs 0) (s.regs 3)))
  else if s.pc = btcdAMD64GoRecoverBase then some (ret s 0 0 0 s.mem)
  else none

/-- No other entry point has a reply. -/
theorem no_taproot {s : State} (far : s.pc ∉ taprootEntries) : taprootReply s = none := by
  simp only [taprootEntries, List.mem_cons, List.not_mem_nil, or_false, not_or] at far
  simp only [taprootReply, far, ite_false]

end BtcLean.Impl.ISA.X86.Services
