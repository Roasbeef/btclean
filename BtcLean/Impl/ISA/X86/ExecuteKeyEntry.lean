import BtcLean.Impl.ISA.X86.ExecuteKeyCaller

/-!
  # The caller of btcd's x86-64 engine for a key script, given the opcode

  The runs of opcodeCheckSig are an assumption here.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

/-- What the caller, the linked program and the runtime provide, together with
the runs of the opcode. -/
structure KeyEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    {sigBytes pk : List UInt8}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sigBytes.length)
    (flags : Script.Flags) (answer : Except Script.ScriptError Bool) (prior : List Script.Token)
    (sig key : Script.Token) : Prop
    extends KeyCaller p live respond m r f old fs ra (pk := pk) at_ flags where
  /-- For every returned engine, the frames of Execute lie outside the objects,
  the runtime answers the calls of Execute, and the opcode returns the answer. -/
  later : ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m
      at_.script (word sigBytes.length) at_.cap s →
    DisjointRead main (24 * 1003) (child old) 440 ∧ DupFrame p live old vm main 1003 ∧
      DisjointRead (dupBase (child old)) 148 pair 48 ∧
      KeyRuns p live respond m old fs vm pair main ra at_.script at_.cap r sigBytes pk
        (pushWidth prior) prior.length flags answer sig key s

end BtcLean.Impl.ISA.X86.Execute
