import BtcLean.Impl.ISA.RV64.EngineWitnessHashLayout

/-!
  # Executable OP_HASH160 at the reached RV64 call

  The constructor, script switch and dispatcher all use the
  same memory containing the pinned handler. The proof stops
  before the handler's first instruction.

  Checked claims:
  * The complete executable text survives both scripts' checked prefixes.
  * The reached call retains the signature and both references to the key.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

/-- The checked path to the call preserves the linked handler and its permissions. -/
theorem HashRunAt.handler {m : Memory} {w : State}
    (run : HashRunAt m i sig h signature key w)
    (image : Loaded live old m btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)) :
    Loaded live old w.mem btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, atCall, _⟩ := run
  exact image.after atCall.kept

/-- The selected input reaches the OP_HASH160 call with its executable image intact. -/
def MappedRun (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ∃ w, HashRunAt (HashLayout.memory i count sig (Script.payToPubKeyHashScript h))
      i sig h signature key w ∧
    Loaded live old w.mem btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)

/-- Two complete pushes reach the linked handler on the expanded caller layout. -/
theorem mapped (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    MappedRun i count sig h signature key := by
  let pk := Script.payToPubKeyHashScript h
  let m := HashLayout.memory i count sig pk
  have sigSmall := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have start : pk = 118 :: 169 :: 20 :: (h ++ [136, 172]) := keyHashEncoding size
  have pkSize : pk.length = 25 := keyHashLength size
  have pkSmall : pk.length ≤ 10000 := by omega
  have prior := DupLayout.ordered valid fit sigSmall pkSmall
  have ok := HashLayout.ordered valid fit sigSmall pkSmall
  let e := HashLayout.entry ok valid fit
  obtain ⟨env, support⟩ := HashLayout.setup ok
  have image := HashLayout.image ok
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses sigSmall
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) pkSmall
  have images : Images permissions live old m :=
    ⟨HashLayout.reload ok 19 rfl (text 27 rfl (by decide +kernel)),
      HashLayout.reload ok 20 rfl (text 28 rfl (by decide +kernel)),
      HashLayout.reload ok 18 rfl (text 26 rfl (by decide +kernel))⟩
  have drop : DropImages permissions live old m :=
    ⟨HashLayout.reload ok 28 rfl (text 35 rfl (by decide +kernel)),
      HashLayout.reload ok 14 rfl (text 22 rfl (by decide +kernel)),
      HashLayout.reload ok 10 rfl (text 18 rfl (by decide +kernel)),
      HashLayout.reload ok 37 rfl (descriptor 43 rfl (by decide +kernel))⟩
  have code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) :=
    HashLayout.reload ok 16 rfl (text 24 rfl (by decide +kernel))
  have jump : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :=
    HashLayout.reload ok 23 rfl (text 30 rfl (by decide +kernel))
  obtain ⟨s, u, ret, via, step, before, t, trace, ready, original, top, copy, control, _⟩ :=
    reachOn (i := i) (count := count) (pk := pk) (rest := 20 :: (h ++ [136, 172]))
      unlock sigSmall start pkSize e rfl rfl env support (HashLayout.guard ok) image first second
      images drop code jump (HashLayout.reload ok 29 rfl (DupLayout.helper prior))
  rw [pkSize] at second
  obtain ⟨w, run⟩ := toHash (h := h) ret via step before trace ready original top copy
    control env images image second code jump size
  exact ⟨w, run, run.handler (HashLayout.handler ok)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
