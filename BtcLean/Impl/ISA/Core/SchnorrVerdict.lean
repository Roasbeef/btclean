import BtcLean.Impl.ISA.ShaReply
import BtcLean.Script.Spend.CheckContext

/-!
  # The reference verdict on a Schnorr signature in memory

  Core's checker reads a signature through a pointer and a length. A
  signature of 65 bytes ends with its hash type. Each failure has a
  numeric script error.

  Checked claims:
  * A bad length and an explicit zero byte give their own errors.
  * In every other case the reference verifies the first 64 bytes under
    the hash type that Core reads.
-/

namespace BtcLean.Impl.ISA.Core.SchnorrVerdict

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Script (CheckContext SpendContext SpendError)
open ShaReply (argument)

/-- The numbers of the three Schnorr errors in Core's ScriptError. -/
def number : SpendError → Word
  | .schnorrSigSize => 44
  | .schnorrSigHashType => 45
  | _ => 46

/-- The hash type of a signature at `sig` with `len` bytes. -/
def kind (m : Memory) (sig len : Word) : UInt8 :=
  if len = 65 then UInt8.ofBitVec (m (sig + 64#64)) else 0

/-- The place for the error is written only after a failure. -/
def report (err : Word) (verdict : Except SpendError Unit) : List (Word × Nat) :=
  if err = 0 then [] else
    match verdict with
    | .ok _ => []
    | .error _ => [(err, 4)]

variable {ctx : CheckContext} {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}
  {m : Memory} {sig len : Word} {key : List UInt8}

private theorem long (m : Memory) (sig : Word) :
    argument m sig 65#64 = argument m sig 64#64 ++ [UInt8.ofBitVec (m (sig + 64#64))] :=
  List.ofFn_succ_last (n := 64) (f := fun i => UInt8.ofBitVec (m (sig + BitVec.ofNat 64 i.val)))

/-- Every length other than 64 and 65 is an error. -/
theorem size (one : len ≠ 64) (two : len ≠ 65) :
    ctx.checkSchnorrSignature annex ext (argument m sig len) key = .error .schnorrSigSize := by
  have count : (argument m sig len).length = len.toNat := by simp [argument]
  have short : (argument m sig len).length ≠ 64 := by
    rw [count]
    exact fun eq => one (BitVec.eq_of_toNat_eq eq)
  have long : (argument m sig len).length ≠ 65 := by
    rw [count]
    exact fun eq => two (BitVec.eq_of_toNat_eq eq)
  rw [CheckContext.checkSchnorrSignature_bad (by
    rw [SpendContext.schnorrHashType, ite_eq_right short, ite_eq_right fun both => long both.1])]
  exact SpendContext.checkSchnorrSignature_of_length_ne _ annex ext key short long

/-- An explicit zero byte is an error. -/
theorem zero (size : len = 65) (byte : kind m sig len = 0) :
    ctx.checkSchnorrSignature annex ext (argument m sig len) key =
      .error .schnorrSigHashType := by
  subst size
  replace byte : UInt8.ofBitVec (m (sig + 64#64)) = 0 := byte
  have count : (argument m sig 65).length = 65 := by simp [argument]
  have last : (argument m sig 65).getLast? = some 0 := by
    rw [show argument m sig 65 = _ from long m sig, byte]
    simp
  rw [CheckContext.checkSchnorrSignature_bad (by
    rw [SpendContext.schnorrHashType, ite_eq_right (by rw [count]; decide),
      ite_eq_right fun both => both.2 last])]
  exact SpendContext.checkSchnorrSignature_zero_hashType _ annex ext key count last

/-- Otherwise the first 64 bytes are verified under the hash type. -/
theorem body (whole : key.length = 32) (good : len = 64 ∨ len = 65 ∧ kind m sig len ≠ 0) :
    ctx.checkSchnorrSignature annex ext (argument m sig len) key =
      ctx.verifySchnorrWith annex ext key (kind m sig len) (argument m sig 64#64) := by
  refine CheckContext.checkSchnorrSignature_body whole ?_
  rcases good with rfl | ⟨rfl, byte⟩
  · have count : (argument m sig 64).length = 64 := by simp [argument]
    have none : kind m sig 64 = 0 := rfl
    rw [SpendContext.schnorrHashType, ite_eq_left count, none]
    rfl
  · replace byte : UInt8.ofBitVec (m (sig + 64#64)) ≠ 0 := byte
    have count : (argument m sig 65).length = 65 := by simp [argument]
    have form : argument m sig 65 = _ := long m sig
    have last : (argument m sig 65).getLast? = some (UInt8.ofBitVec (m (sig + 64#64))) := by
      rw [form]
      simp
    have front : (argument m sig 65).dropLast = argument m sig 64#64 := by
      rw [form]
      simp
    have is : kind m sig 65 = UInt8.ofBitVec (m (sig + 64#64)) := rfl
    rw [SpendContext.schnorrHashType, ite_eq_right (by rw [count]; decide),
      ite_eq_left ⟨count, by rw [last]; simpa using byte⟩, last, front, is]
    rfl

end BtcLean.Impl.ISA.Core.SchnorrVerdict
