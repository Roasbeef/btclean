import BtcLean.Impl.ISA.RV64.EngineWitnessHashReady

/-!
  # The key-hash script's direct twenty-byte push on RV64

  Checked claims:
  * At byte two the independent token consumes the expected hash
    and leaves precisely OP_EQUALVERIFY and OP_CHECKSIG.
  * The linked tokenizer and dispatcher install the actual script
    slice at depth three and return with nil error.
  * All lower items and the computed digest survive these writes.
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

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q z : State} {x : Word}


/-- Byte two pushes the following twenty bytes, whatever their values.
The suffix after that token starts with OP_EQUALVERIFY. -/
theorem expectedRead (size : h.length = 20) :
    let pk := Script.payToPubKeyHashScript h
    ∃ inside : 2 < pk.length, Parses (pk.drop 2) ∧
      Script.Token.read pk[2] (pk.drop 3) = some (⟨20, h⟩, [136, 172]) := by
  have read := Script.Token.read_pushEncoding (data := h) (by omega) [136, 172]
  rw [size] at read
  simp only [keyHashEncoding size, List.drop_succ_cons, List.drop_zero]
  refine ⟨by simp, ?_, ?_⟩
  · refine (parses_cons _ _).mpr ⟨_, _, read, ?_⟩
    exact (parses_cons _ _).mpr ⟨⟨136, []⟩, [172], rfl,
      (parses_cons _ _).mpr ⟨⟨172, []⟩, [], rfl, parses_nil⟩⟩
  exact read

/-- The fourth stack slot is the twenty-byte locking hash. Its
capacity includes the two remaining script bytes. -/
def PushedHash (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (z w : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  CheckedTrace permissions z w ∧
  PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1 pk 23 25 4 2 2 w ∧
  HashItems m w.mem sig signature key ∧
  PushItem permissions live m old (window 2) 0x9000 3 2 25 ⟨20, h⟩ w.mem ∧
  SliceAt w.mem (StackPush.slot (window 2) 3) 0x9003 20 22 ∧
  (∀ j (hj : j < h.length), w.mem (0x9003 + word j) = h[j].toBitVec) ∧
  pk.drop 23 = [136, 172] ∧
  ∃ start, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      (Split.regs i pk) m 0xc000 (word sig.length) (word sig.length) start ∧
    PushControl (window 0) start.mem w.mem

/-- The fourth stack slot receives the commitment. A caller's fixed
fields before this Step are retained after the update. -/
theorem ReadyHash.pushHolding (before : ReadyHash m i sig h signature key t z)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (size : h.length = 20) :
    ∃ w, PushedHash m i sig h signature key z w ∧
      (FromConstructor m i sig h z.mem → FromConstructor m i sig h w.mem) := by
  obtain ⟨_, ready, items, start, ret, control⟩ := before
  have clear := (objectsClear ret apart).1
  obtain ⟨_, frame, array, _⟩ := Split.callsAt _ _ _ _ _ ret
  obtain ⟨_, _, _, _, success⟩ := id ret
  obtain ⟨inside, parses, token⟩ := expectedRead size
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨tail, _, w, trace, done, item, slots, preserved, _, effects, after⟩ :=
    PushReady.pushEffects (capacity := word 25) (token := ⟨20, h⟩)
      (r := Split.regs i (Script.payToPubKeyHashScript h)) ready (.inr rfl)
      (.of success) env images image ctx code dispatch (readable (by decide)) clear stackClear
      frame array (by decide) small inside parses token
      (by dsimp only; decide) (by dsimp only; decide)
      (show h.length ≤ 520 by omega)
  have next : 2 + (Script.Token.mk 20 h).byteSize = 23 := by
    simp [Script.Token.byteSize, Script.Token.lengthFieldSize, size]
  rw [next] at done tail
  refine ⟨w, ?_, fun fixed => fixed.commitment effects after⟩
  refine ⟨trace, done, items.keep done.kept slots (items.digest.push effects after),
    item, ?_, item.2.1, tail.symm, start, ret, control.trans preserved⟩
  have header := item.1
  change SliceAt _ _ _ (word h.length) _ at header
  rw [size] at header
  exact header

/-- The checked push transfers the script slice through the real
dispatcher and method returns without changing the earlier slots. -/
theorem ReadyHash.push (before : ReadyHash m i sig h signature key t z)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (size : h.length = 20) :
    ∃ w, PushedHash m i sig h signature key z w := by
  obtain ⟨w, pushed, _⟩ := before.pushHolding env images image ctx code dispatch size
  exact ⟨w, pushed⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
