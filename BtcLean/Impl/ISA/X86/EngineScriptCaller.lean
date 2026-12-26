import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.X86.EngineBadScript

/-!
  # A caller of the x86-64 constructor with any two scripts

  The facts here are enough until NewEngine has looked at both scripts. They say nothing about
  the witness.

  Checked claims: the caller knows the four bits of the flags argument that NewEngine tests in
  this part.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the caller, the linked program and the runtime provide until NewEngine has looked at
both scripts. The scripts can be too long, and their pushes can be incomplete. -/
structure ScriptCaller (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs : Word) {i count : Nat}
    {sig pk : List UInt8}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length)
    (flags : Script.Flags) : Prop where
  /-- The stack pointer of the caller. -/
  top : r 4 = old + 200
  /-- The register that Go keeps at zero. -/
  zero : r 46 = 0 ∧ r 47 = 0
  /-- The return link is a user address. -/
  link : (readLE m (r 4) 8).toNat < 2 ^ 47
  /-- The flags argument holds the consensus flags. -/
  mask : (r 8).truncate 32 = Spend.btcdFlagWord flags
  /-- The length of the locking script. -/
  size : r 3 = word pk.length
  /-- The unlocking script. -/
  unlocking : ScriptInput p live m old (r 14) at_.script at_.cap sig
  /-- The locking script. -/
  locking : ScriptInput p live m old (r 14) (r 0) (r 1) pk
  /-- The linked code of the constructor, and the frame of the wrapper. -/
  setup : Setup p live old m
  /-- The tokenizer and its tables. -/
  parser : ParserImage p live m old (r 14)
  /-- The function that looks for other opcodes than pushes. -/
  scanner : PushImage p live m old
  /-- The live bytes lie outside all frames. -/
  free : StackClearAt true live old
  /-- The runtime allocates the engine and the pair of script slices. -/
  objects : Objects p live respond old fs r f m
  /-- The engine lies outside all frames. -/
  engine : ∀ vm t, ViaObject p live respond old (r 14) fs (btcdAMD64NewEngineBase + 261)
    btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t →
    ClearAt true old vm 440
  /-- So does the pair. -/
  array : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t → ClearAt true old pair 48

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {f : Flags} {old fs : Word} {i count : Nat} {sig pk : List UInt8}
  {flags : Script.Flags}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}

/-- The policy rules are off, and the last bit is the rule for P2SH. -/
theorem ScriptCaller.bits (h : ScriptCaller p live respond m r f old fs (pk := pk) at_ flags) :
    (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = flags.p2sh := by
  rw [h.mask]
  generalize flags = f
  cases f
  decide +revert +kernel

end BtcLean.Impl.ISA.X86.NewEngine
