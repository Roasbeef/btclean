import BtcLean.Impl.ISA.X86.EcdsaDispatch
import BtcLean.Impl.ISA.X86.MultisigParsed

/-!
  # The signature check of a pair in btcd's opcodeCheckMultiSig on x86-64

  With a parsed signature the walk parses the key, computes the signature hash
  and checks the signature.

  Checked claims:
  * The walk counts the signature as matched exactly when the Script rule for
    one ECDSA check accepts the pair.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Item Turn answerFrom Signs)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp rec : Word}
  {depth i j index cost fee hashFee checkFee : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {ctx : SpendContext} {script msg : List UInt8} {start first m : Memory}
  {t : Taken} {key sig : Item} {s u : State} {method : UInt8} {kind : BitVec 32}

/-- The parser reads the key. -/
theorem key_parsed
    (h : Walked p H I sp depth c flags start first t cost (holdWords c t i j key sig kind) m)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (turn : Turn c t.recs i j rec key sig)
    (enters : Enters btcdAMD64ECDSAPubKeyParsesBase (here + 2963) sp c.thread m u)
    (args : u.regs 0 = key.ptr ∧ u.regs 3 = word key.bytes.length ∧ u.regs 1 = word key.cap)
    (room : cost + fee ≤ H.room first) :
    Served p lib (fun v => (Runs (here + 2963) sp c.thread v ∧ (v.regs 0).truncate 8 =
        (if Spend.keyParses key.bytes then 1 else 0 : BitVec 8)) ∧
      Walked p H I sp depth c flags start first t (cost + fee)
        (holdWords c t i j key sig kind) v.mem) u := by
  obtain ⟨u0, u3, u1⟩ := args
  obtain ⟨d, fits, parses⟩ := needs.keys
  have k := h.paused.begin
  have k0 := k.entered enters needs.deep
  have used := h.paused.grown.room
  have left := k0.effect.grown.room
  refine (parses key.bytes u (enters.enter k.frame needs.keyCode fits (by decide) (by decide))
    (by rw [u0, u3, u1]
        exact k0.slice_in enters fits (by decide)
          (item_slice h.paused.frame (env.key_at turn)))
    (env.key_at turn).2.2.1 (by omega)).mono fun v ⟨back, bit, effect⟩ => ?_
  exact ⟨⟨enters.back back, bit⟩,
    (h.replied enters needs.deep effect (of_decide_eq_true rfl) (by decide)).2⟩

/-- The slice at `ptr` holds the signature hash. -/
def Digested (p : Permissions) (H : GoHeap) (sp : Word) (depth : Nat) (ptr : Word)
    (msg : List UInt8) (m : Memory) : Prop :=
  Source p H ⟨sp, depth, layout.top⟩ m ptr 32 ∧ RV64.Deletion.Stored ptr msg m

/-- The hash call returns the signature hash. -/
theorem digested
    (h : Walked p H I sp depth c flags start first t cost
      (holdWords c t i j key sig (Legacy.kindOf method)) m)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (parses : Spend.Parses t.code) (cached : writerAssert.Cached p H first)
    (valid : index < Spend.TxRead.count start (c.vm + 8 + 8))
    (enters : Enters btcdAMD64CalcSignatureHashBase (here + 3217) sp c.thread m u)
    (args : u.regs 0 = t.src ∧ u.regs 3 = word t.code.length ∧ u.regs 1 = word t.cap ∧
      (u.regs 7).truncate 32 = Legacy.kindOf method ∧ u.regs 6 = c.vm + 8 ∧
      u.regs 8 = word index)
    (room : cost + Legacy.charge H hashFee t.code.length start (c.vm + 8) ≤ H.room first) :
    Served p lib (fun v => (Runs (here + 3217) sp c.thread v ∧ v.regs 3 = 32 ∧ v.regs 1 = 32) ∧
      Digested p H sp depth (v.regs 0) (legacyBody t.code
        (Spend.TxRead.body start (c.vm + 8)) index method.toUInt32).val v.mem ∧
      Walked p H I sp depth c flags start first t
        (cost + Legacy.charge H hashFee t.code.length start (c.vm + 8))
        (holdWords c t i j key sig (Legacy.kindOf method)) v.mem) u := by
  obtain ⟨u0, u3, u1, u7, u6, u8⟩ := args
  obtain ⟨d, fits, digest⟩ := needs.digest
  have k := h.paused.begin
  have k0 := k.entered enters needs.deep
  have used := h.paused.grown.room
  have left := k0.effect.grown.room
  obtain ⟨tx, sized, body, count, price⟩ := env.tx_now (H := H) k0.frame
  refine (Legacy.calcSignatureHash_run (code := t.code)
    (enters.enter k.frame digest.code fits (by decide) (by decide)) digest le_rfl
    { source := k.passes enters fits (by decide) h.coded.source
      stored := k.bytes enters needs.deep h.coded.source h.coded.bytes
      bound := h.coded.small
      fits := h.coded.room.1
      limit := h.coded.room.2
      room := by
        have : H.charge t.code.length ≤ Legacy.charge H hashFee t.code.length start (c.vm + 8) :=
          Nat.le_add_right _ _
        omega
      parses := parses } u0 u3 u1 u7 u6 u8
    (tx.mono fun _ => k0.lends enters fits (by decide)) sized (by rw [count]; exact valid)
    (k0.effect.cached (h.paused.stage.effect.cached cached)) (by rw [price]; omega)).mono
    fun v ⟨back, hash, effect⟩ => ?_
  rw [price] at effect
  rw [body] at hash
  obtain ⟨k1, h1⟩ := h.replied enters needs.deep effect (of_decide_eq_true rfl) (by decide)
  exact ⟨⟨enters.back back, hash.len, hash.room⟩, ⟨.owned (hash.new.owned k0.frame), hash.stored⟩,
    h1⟩

end BtcLean.Impl.ISA.X86.Multisig
