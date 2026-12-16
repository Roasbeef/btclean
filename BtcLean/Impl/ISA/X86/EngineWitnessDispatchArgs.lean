import BtcLean.Impl.ISA.X86.EngineWitnessDispatchInvoke

/-!
  # The three inputs at the reached ECDSA primitive

  Checked claims:
  * The key, DER prefix and digest have their original capacity
    words and measured pointers and lengths at the call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


variable {q r : State} {h : List UInt8}

/-- Both payload capacities and the digest capacity follow the
three active slice headers written by the verifier. -/
theorem DispatchCall.capacities (call : DispatchCall y d) :
    readLE d.mem (packetPtr + 24) 8 = readLE y.mem (resultSP + 432 + 72) 8 ∧
    readLE d.mem (packetPtr + 48) 8 = readLE y.mem (resultSP + 432 + 48) 8 ∧
    readLE d.mem (packetPtr + 96) 8 = y.regs 1 := by
  rw [call.mem]
  rw [show packetPtr + 24 = removalSP + 8 + word (56 + 16) by decide]
  rw [show packetPtr + 48 = removalSP + 8 + word (80 + 16) by decide]
  rw [show packetPtr + 96 = removalSP + 8 + word (128 + 16) by decide]
  unfold dispatchMem dispatchFields dispatchSlice
  have old : ∀ a : Word, DisjointRead (removalSP + 8) 152 a 8 →
      readLE (checkBlankMem y.mem (removalSP + 8)) a 8 = readLE y.mem a 8 :=
    fun a => checkBlankMem_frame a 8
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store, readLE_store64, old, and_self]

/-- The linked primitive receives both original operand headers
and the actual shortened DER length, plus the returned hash. -/
theorem DispatchAt.inputs (reached : DispatchAt j a e)
    (crypto : CryptoAt e g f)
    (invoke : RemovalEntry r x j) (step : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b) (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (ok : q.regs 7 = 0) :
    f.regs 0 = out.regs 0 ∧ f.regs 3 = out.regs 3 ∧ f.regs 1 = out.regs 1 ∧
    f.regs 7 = out.regs 7 ∧ f.regs 6 = out.regs 6 + -1 ∧ f.regs 8 = out.regs 8 ∧
    f.regs 9 = a.regs 0 ∧ f.regs 10 = a.regs 3 ∧ f.regs 11 = a.regs 1 := by
  obtain ⟨start, _, _, _, _, der, pub, _⟩ :=
    route.receiver copy built back choice run ok
  rw [start.2.1] at der pub
  have prior := invoke.frame step
  have pull : ∀ (addr : Word), (removalSP + 160).toNat ≤ addr.toNat →
      addr.toNat + 8 ≤ patternPtr.toNat → readLE a.mem addr 8 = readLE j.mem addr 8 := by
    intro addr lo hi
    exact (reached.call.frame _ _ (separate (by decide) (hi.trans (by decide))
      (.inl (le_trans (by decide) lo)))).symm.trans (reached.upper _ _ lo hi)
  obtain ⟨pk, pl, dk, dl, hp, hl⟩ := reached.call.words
  obtain ⟨pc, dc, hc⟩ := reached.call.capacities
  have args := crypto.args
  unfold DispatchArgs at args
  rw [pk, pl, pc, dk, dl, dc, hp, hl, hc] at args
  obtain ⟨a0, a3, a1, a7, a6, a8, h9, h10, h11⟩ := args
  refine ⟨a0.trans ?_, a3.trans ?_, a1.trans ?_, a7.trans ?_,
    a6.trans ?_, a8.trans ?_, h9, h10, h11⟩
  all_goals
    rw [pull _ (by decide) (by decide), prior _ _ (separate (by decide) (by decide) (by decide))]
  · exact pub.1
  · exact pub.2.1
  · exact pub.2.2
  · exact der.1
  · exact der.2.1
  exact der.2.2

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
