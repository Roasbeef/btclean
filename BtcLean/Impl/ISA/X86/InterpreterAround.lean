import BtcLean.Impl.ISA.X86.InterpreterResume
import BtcLean.Impl.ISA.X86.InterpreterServices
import BtcLean.Impl.ISA.X86.InterpreterTimelockArgs

/-!
  # The surroundings of one call of EvalScript on x86-64

  The same facts hold for every signature version. Only the objects for an
  ECDSA signature check are limited to the versions before tapscript. The
  objects for the signature check of a tapscript are not part of this
  contract. They belong to the proofs about its three signature opcodes.

  Checked claims:
  * `EvalAround.owning`, `EvalAround.at_`: the facts do not depend on the
    local variables of the call.
  * `EvalAround.versions`: the version is 0, 1 or 3.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState SigVersion SpendContext)
open BtcLean.Secp256k1 (Point)

/-- The signature version in Core's encoding. -/
def versionCode : SigVersion → Word
  | .base => 0
  | .witnessV0 => 1
  | .tapscript => 3

/-- Before tapscript it is the encoding of the ECDSA check. -/
theorem versionCode_old {version : SigVersion} (old : version.isPreTapscript = true) :
    versionCode version = versionWord version := by
  cases version
  · rfl
  · rfl
  · cases old

/-- The facts that hold during the whole call and do not mention its local
variables. The reference context `c` describes the same call. -/
structure EvalAround (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs : Word) (E : EvalCall) (table tx cache : Word) (ctx : SpendContext)
    (c : Context) (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    Prop where
  /-- The library functions and the tables. -/
  services : Services p H lib S base encode pair
  /-- The frame, the arguments and the script. -/
  fixed : EvalFixed p H lib S base start fs E
  /-- The flags in Core's encoding. -/
  flagsArg : E.flags = Eval.Consensus.argument c.flags
  /-- The version in Core's encoding. -/
  versionArg : E.version = versionCode c.sigVersion
  /-- The objects behind the two timelock checks. -/
  timelock : TimelockArgs p H S base E.checker table tx ctx
  /-- The script of the reference. -/
  code : E.code = c.script
  /-- The first timelock check of the reference. -/
  lockTime : c.checker.checkLockTime = ctx.checkLockTime
  /-- The second one. -/
  sequence : c.checker.checkSequence = ctx.checkSequence
  /-- Before tapscript the objects behind the ECDSA check are in place, and
  the reference has the same check. -/
  ecdsa : c.sigVersion.isPreTapscript = true →
    EvalSpend p H S base E table tx cache ctx c.flags c.sigVersion ∧
      c.checker = ctx.signatureChecker none none

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {blocks : List (Word × Nat)} {s : ExecState} {L : Layout}

/-- The checker, the flags and the version before tapscript. -/
theorem EvalAround.spend
    (h : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (old : c.sigVersion.isPreTapscript = true) :
    EvalSpend p H S base E table tx cache ctx c.flags c.sigVersion := (h.ecdsa old).1

/-- The transaction checks of the reference before tapscript. -/
theorem EvalAround.checker
    (h : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (old : c.sigVersion.isPreTapscript = true) : c.checker = ctx.signatureChecker none none :=
  (h.ecdsa old).2

/-- The facts for a call before tapscript. -/
theorem EvalAround.of_spend (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H S base E table tx cache ctx c.flags c.sigVersion)
    (code : E.code = c.script) (checker : c.checker = ctx.signatureChecker none none) :
    EvalAround p H lib S base start fs E table tx cache ctx c encode pair where
  services := services
  fixed := fixed
  flagsArg := spend.flagsArg
  versionArg := spend.versionArg.trans (versionCode_old (by
    rcases spend.ecdsa with eq | eq <;> rw [eq] <;> rfl)).symm
  timelock := spend.timelock
  code := code
  lockTime := by rw [checker]; rfl
  sequence := by rw [checker]; rfl
  ecdsa _ := ⟨spend, checker⟩

/-- The version is one of the three for scripts. -/
theorem EvalAround.versions
    (h : EvalAround p H lib S base start fs E table tx cache ctx c encode pair) :
    E.version = 0 ∨ E.version = 1 ∨ E.version = 3 := by
  rw [h.versionArg]
  cases c.sigVersion
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- The call runs a tapscript if the reference does. -/
theorem EvalAround.tap
    (h : EvalAround p H lib S base start fs E table tx cache ctx c encode pair) :
    E.version = 3#64 ↔ c.sigVersion = .tapscript := by
  rw [h.versionArg]
  cases c.sigVersion <;> decide

/-- The facts do not depend on the local variables. -/
theorem EvalAround.owning
    (h : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (fixed : EvalFixed p H lib S base m fs ((E.during s L).owning blocks)) :
    EvalAround p H lib S base m fs ((E.during s L).owning blocks) table tx cache ctx c encode
      pair :=
  ⟨h.services, fixed, h.flagsArg, h.versionArg, h.timelock, h.code, h.lockTime, h.sequence,
    fun old => ⟨(h.spend old).owning, h.checker old⟩⟩

/-- Neither do they depend on the position of the reader. -/
theorem EvalAround.at_
    (h : EvalAround p H lib S base start fs E table tx cache ctx c encode pair) (z : Word) :
    EvalAround p H lib S base start fs (E.at_ z) table tx cache ctx c encode pair :=
  ⟨h.services, h.fixed.at_ z, h.flagsArg, h.versionArg, h.timelock, h.code, h.lockTime, h.sequence,
    fun old => ⟨(h.spend old).at_ z, h.checker old⟩⟩

end BtcLean.Impl.ISA.X86.Interpreter
