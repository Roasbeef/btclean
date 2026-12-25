import BtcLean.Impl.ISA.RV64.EngineWitnessKeyHash
import BtcLean.Impl.ISA.RV64.ExecuteHashStep

/-!
  # The P2PKH handler call on RV64

  Reuse the same caller, inputs and runtime responses as the
  two-push OP_DUP proof. The new segment enters the linked
  OP_HASH160 handler. It does not fetch the handler body.

  Checked claims:
  * The second locking opcode raises the charge to two.
  * All three headers and their backing bytes survive the dispatch.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The concrete constructor, script switch and checked OP_DUP all
precede the call to opcodeHash160. Both key slots point into the
same scriptSig buffer at the reached handler entry. -/
def HashRunAt (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (w : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  let r := Split.regs i pk
  ∃ s u t, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      r m 0xc000 (word sig.length) (word sig.length) s ∧
    ViaConversion permissions (prior 5) respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s 0x5000) u ∧
    PushReady live m old (window 0) (window 2) 0x5000 (r 27) 0x9000 1 pk 0 25 2 0 0 u ∧
    PushItems permissions live m old (window 2) 0xc000 sig.length [signature, key] u.mem ∧
    CheckedTrace permissions u t ∧
    PushReady live m old (window 0) (window 2) 0x5000 (r 27) 0x9000 1 pk 1 25 3 1 1 t ∧
    CheckedTrace permissions t w ∧
    AtHash permissions live m old (window 0) (window 2) 0x5000 (r 27) 0x9000 1 pk
      1 25 3 1 1 t w ∧
    PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature w.mem ∧
    PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length key w.mem ∧
    PushItem permissions live m old (window 2) 0xc000 2 signature.byteSize sig.length key w.mem ∧
    PushControl (window 0) s.mem w.mem ∧
    w.pc = btcdRV64OpcodeHash160Base ∧ w.regs 1 = btcdRV64DispatchOpcodeBase + 2710 ∧
    readLE w.mem (window 0 + 160) 8 = 1 ∧ readLE w.mem (window 0 + 376) 8 = 2

/-- The original two-push caller reaches the hash function's linked address. -/
def HashRun (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ∃ w, HashRunAt (DupLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key w

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

/-- The charged hash call starts at the supplied post-DUP Step.
The returned state carries both the spend prefix and that exact Step frame. -/
theorem toHashAt {m : Memory} {s u t : State}
    (ret : Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      (Split.regs i (Script.payToPubKeyHashScript h)) m 0xc000
        (word sig.length) (word sig.length) s)
    (via : ViaConversion permissions (prior 5) respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s 0x5000) u)
    (first : PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 0 25 2 0 0 u)
    (before : PushItems permissions live m old (window 2) 0xc000 sig.length [signature, key] u.mem)
    (trace : CheckedTrace permissions u t)
    (ready : PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 1 25 3 1 1 t)
    (sigItem : PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature t.mem)
    (keyItem : PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length
      key t.mem)
    (copy : PushItem permissions live m old (window 2) 0xc000 2 signature.byteSize sig.length
      key t.mem)
    (control : PushControl (window 0) s.mem t.mem)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (size : h.length = 20) :
    ∃ w, HashRunAt m i sig h signature key w ∧
      AtHash permissions live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
        (Script.payToPubKeyHashScript h) 1 25 3 1 1 t w := by
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have clear := (objectsClear ret apart).1
  obtain ⟨_, frame, array, _⟩ := Split.callsAt _ _ _ _ _ ret
  obtain ⟨_, _, _, _, success⟩ := id ret
  obtain ⟨w, call, post⟩ := PushReady.hash (capacity := word 25)
    (r := Split.regs i (Script.payToPubKeyHashScript h)) ready (.inr rfl) (.of success) env
    images image ctx code dispatch (readable (by decide)) clear stackClear frame
    array (by decide) (by decide) small (by rw [keyHashLength size]; decide)
    (by simp [keyHashEncoding size])
  exact ⟨w, ⟨s, u, t, ret, via, first, before, trace, ready, call, post,
    sigItem.keep post.previous (by decide) post.kept,
    keyItem.keep post.previous (by decide) post.kept,
    copy.keep post.previous (by decide) post.kept, control.trans post.control, post.call.1,
    post.call.2.1, post.opcode, post.charged⟩, post⟩

/-- With the same constructor, script switch and three live slots,
the checked next Step reaches the hash handler. This argument is
independent of the concrete layout of the linked methods. -/
theorem toHash {m : Memory} {s u t : State}
    (ret : Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      (Split.regs i (Script.payToPubKeyHashScript h)) m 0xc000
        (word sig.length) (word sig.length) s)
    (via : ViaConversion permissions (prior 5) respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s 0x5000) u)
    (first : PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 0 25 2 0 0 u)
    (before : PushItems permissions live m old (window 2) 0xc000 sig.length [signature, key] u.mem)
    (trace : CheckedTrace permissions u t)
    (ready : PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 1 25 3 1 1 t)
    (sigItem : PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature t.mem)
    (keyItem : PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length
      key t.mem)
    (copy : PushItem permissions live m old (window 2) 0xc000 2 signature.byteSize sig.length
      key t.mem)
    (control : PushControl (window 0) s.mem t.mem)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (size : h.length = 20) :
    ∃ w, HashRunAt m i sig h signature key w := by
  obtain ⟨w, run, _⟩ := toHashAt ret via first before trace ready sigItem keyItem copy
    control env images image ctx code dispatch size
  exact ⟨w, run⟩

/-- For any 20-byte hash and two unlocking pushes, Step charges
OP_HASH160 and calls its handler. The index still denotes byte one. -/
theorem dispatch (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashRun i count sig h signature key := by
  let pk := Script.payToPubKeyHashScript h
  let m := DupLayout.memory i count sig pk
  let r := Split.regs i pk
  have small : pk.length ≤ 10000 := (keyHashLength size).le.trans (by decide)
  have ok := DupLayout.ordered valid fit (unlock.pairLength.trans (by decide)) small
  have env := (DupLayout.setup ok).1
  have image := DupLayout.image ok
  have ctx : ParseInput permissions live m old (r 27) 0x9000 (word 25) pk := by
    rw [← show pk.length = 25 from keyHashLength size]
    exact Split.parsed (by decide) (by decide) (SplitFixture.locking ok)
      (keyHashParses size) small
  have images : Images permissions live old m :=
    ⟨DupLayout.reload ok 19 rfl (text 27 rfl (by decide +kernel)),
      DupLayout.reload ok 20 rfl (text 28 rfl (by decide +kernel)),
      DupLayout.reload ok 18 rfl (text 26 rfl (by decide +kernel))⟩
  obtain ⟨s, u, ret, via, first, before, t, trace, ready, sigItem, keyItem, copy, control, _⟩ :=
    reach valid fit unlock size
  exact toHash ret via first before trace ready sigItem keyItem copy control env images
    image ctx (DupLayout.reload ok 16 rfl (text 24 rfl (by decide +kernel)))
    (DupLayout.reload ok 22 rfl (text 30 rfl (by decide +kernel))) size

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
