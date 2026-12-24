import BtcLean.Impl.ISA.X86.TaprootCheck
import BtcLean.Impl.ISA.X86.TaprootExtension
import BtcLean.Impl.ISA.X86.TaprootFinish
import BtcLean.Impl.ISA.X86.TaprootSingle

/-!
  # The btcd BIP341 signature hash after its options on x86-64

  This module joins the parts of the function in their order.

  Checked claims:
  * For every hash type that BIP341 defines, and for inputs of the stated
    form, the function returns the tagged hash of the whole message.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Script.Sighash.Taproot (anyoneCanPay isSingle)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g q link : Word}
  {depth e fee cost i most : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

/-- What the function takes from the heap after its options. -/
def bodyCost (H : GoHeap) (fee : Nat) : Nat :=
  H.charge 40 + H.charge 120 + H.charge 1 + 22 * fee

/-- The room that the message needs for the spent output. -/
private theorem script (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    ∃ extra, 400 + extra ≤ most ∧ (anyoneCanPay kind = true →
      (Codec.encode (TxRead.output start (readLE start (slot v i) 8))).length ≤ 20 + extra) := by
  by_cases any : anyoneCanPay kind = true
  · obtain ⟨-, -, -, -, -, -, -, -, fits, -⟩ := env.inputs.prev any
    refine ⟨_, fits, fun _ => ?_⟩
    obtain ⟨out, same⟩ : ∃ out, out = TxRead.output start (readLE start (slot v i) 8) := ⟨_, rfl⟩
    have size : out.scriptPubKey.code.val.length =
        TxRead.count start (readLE start (slot v i) 8 + 8) := by
      rw [same]
      exact List.length_ofFn
    have eight : (Codec.encode out.value).length = 8 := rfl
    have nine := CompactSize.encode_length_le (UInt64.ofNat out.scriptPubKey.code.val.length)
    rw [← same]
    change (Codec.encode out.value ++ Codec.encode out.scriptPubKey).length ≤ _
    rw [← Script.Sighash.serializeScriptCode_eq_encode, Script.Sighash.serializeScriptCode,
      List.length_append, List.length_append, eight]
    omega
  exact ⟨0, env.inputs.most, fun yes => absurd yes any⟩

/-- After its options the function returns the tagged hash of the message. For
SINGLE without an output at the index it goes to an error return. -/
theorem body (h : Ready p H sp g depth I start start (Runs (here + 143) sp g) (saved link q v) cost
    s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (deep : e + 80 ≤ depth)
    (canonical : link.toNat < 2 ^ 47) (room : cost + bodyCost H fee ≤ H.room start)
    (bad : isSingle kind = true → ¬i < TxRead.count start (v.tx + 32) →
      ∀ t, Ready p H sp g depth I start start (Runs (here + 1543) sp g) [(184, 8, link)]
        (cost + bodyCost H fee) t → Served p lib post t)
    (next : (isSingle kind = true → i < TxRead.count start (v.tx + 32)) →
      ∀ t d, Runs link (sp + 192) g t → t.regs 0 = d →
      t.regs 3 = 32 → t.regs 1 = 32 → t.regs 7 = 0 → t.regs 6 = 0 →
      GoOwned p H ⟨sp, depth, 272⟩ I d 32 t.mem → (∀ j, j < 32 → ¬H.live start (d + word j)) →
      ShaReply.argument t.mem d 32 =
        Secp256k1.taggedHash "TapSighash" (message start v kind i outs annex ext) →
      GoLocals writerAssert p H ⟨sp, depth, 272⟩ g I start start area [] (cost + bodyCost H fee)
        t.mem → Served p lib post t) : Served p lib post s := by
  obtain ⟨extra, fits, script⟩ := script env
  unfold bodyCost at room bad next
  refine allocate h env (by omega) fun t o t10 ht => ?_
  refine ht.opening t10 env (by omega) fun t none ht => ?_
  refine ht.everyInput env none (by omega) (by omega) fun t t5 ht => ?_
  refine ht.everyOutput env t5 (by omega) (by omega) fun t ht => ?_
  refine ht.signed env (extra := extra) (by omega) (by omega) script fun t ht => ?_
  refine ht.annexed env (by omega) (by omega) fun t ht => ?_
  refine ht.single env (by omega) (by omega) (fun one late t ht => bad one late t ⟨ht.run,
    (ht.seat.locals.forget fun f mem => ?_).weaken (by omega)⟩) fun some t ht => ?_
  · obtain rfl := List.mem_singleton.mp mem
    simp [saved]
  refine ht.extended env deep (by omega) (by omega) fun t ht none => ?_
  refine ht.finish env none (by omega) (by omega) canonical
    fun t d run t0 t3 t1 t7 t6 own free hash locals => ?_
  exact next some t d run t0 t3 t1 t7 t6 own free hash
    ((locals.forget fun _ no => by cases no).weaken (by omega))

end BtcLean.Impl.ISA.X86.Taproot
