import BtcLean.Impl.ISA.Spend.DeletionParses
import BtcLean.Impl.ISA.X86.BaseVerifyBlocks
import BtcLean.Impl.ISA.X86.BaseVerifyGiven
import BtcLean.Impl.ISA.X86.BaseVerifyNeeds
import BtcLean.Impl.ISA.X86.EcdsaDispatch
import BtcLean.Impl.ISA.X86.LegacyRun
import BtcLean.Impl.ISA.X86.RemovalRun

/-!
  # The verify method of btcd's base signature verifier on x86-64

  The method removes the signature from the script code, hashes the transaction
  and checks the signature over this hash.

  Checked claims:
  * Every run from the entry returns the ECDSA verdict over the legacy
    signature hash, for every script code that parses and every signature
    cache that the contract of CheckSignature allows.
  * In the terms of the Script rules this is the check of OP_CHECKSIG.
-/

namespace BtcLean.Impl.ISA.X86.BaseVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Spend.TxRead (body count Spans Sized)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Script.Sighash (legacyBody)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link ptr : Word}
  {depth d fee fee' index : Nat} {I : Word → Prop} {start m : Memory} {method : UInt8}
  {code sig key : List UInt8} {c : Call} {s : State} {C : Word → Prop}

/-- The digest that the method checks. -/
def signed (c : Call) (code sig : List UInt8) (method : UInt8) (index : Nat) (m : Memory) :
    List UInt8 :=
  (legacyBody (findAndDelete code (pushEncoding sig)) (body m (c.vm + 8)) index
    method.toUInt32).val

/-- What one call takes from the heap at most. -/
def charge (H : GoHeap) (fee fee' : Nat) (c : Call) (code sig : List UInt8) (m : Memory) : Nat :=
  Removal.charge H code sig +
    Legacy.charge H fee (findAndDelete code (pushEncoding sig)).length m (c.vm + 8) + fee'

/-- The result of the removal is no longer than the script code. -/
theorem deleted_length (code sig : List UInt8) :
    (findAndDelete code (pushEncoding sig)).length ≤ code.length := by
  unfold findAndDelete
  split
  · exact le_rfl
  exact Script.findAndDeleteFrom_length_le _ _

/-- The method from its frame to the return. -/
private theorem body_run (needs : Needs p lib H depth fee fee' I start C)
    (h : Kept p H layout sp g depth I start m [(160, 8, link)] 0 s.mem)
    (run : Runs here (sp + word 160) g s) (at_ : s.regs 0 = ptr)
    (given : Given p H ⟨sp, depth, layout.top⟩ m ptr c code sig key method index C)
    (back : link.toNat < 2 ^ 47) (room : charge H fee fee' c code sig m ≤ H.room m) :
    Served p lib (fun t => Runs link (sp + word 168) g t ∧
      (t.regs 0).truncate 8 = Ecdsa.verdict key sig.dropLast (signed c code sig method index m) ∧
      Kept p H layout sp g depth I start m [(160, 8, link)] (charge H fee fee' c code sig m)
        t.mem) s := by
  have user := needs.user
  have some' := needs.deep
  unfold charge at room ⊢
  obtain ⟨d, deep, removal⟩ := needs.remove
  refine Served.block (remove h needs.code user some' run at_ given.source given.holds)
    fun t ⟨q, k, at_, t0, t3, t1, t7, t6⟩ => ?_
  have k0 := k.entered at_ some'
  have left := k0.effect.grown.room
  refine (Removal.removeSignature_run (at_.enter k.frame removal.code (d := 184 + d) deep
    (by decide) (by decide)) removal le_rfl
    (k.passes at_ deep (by decide) (k.source given.script.1))
    (fun i hi => (k0.same given.script.1 i hi).trans (given.script.2 i hi)) given.bound.1
    given.bound.2.1 given.bound.2.2 (k.passes at_ deep (by decide) (k.source given.signature.1))
    (fun i hi => (k0.same given.signature.1 i hi).trans (given.signature.2 i hi)) given.short.1
    (by omega) t0 t3 t1 t7 t6).bind fun u ⟨back', out, _, effect⟩ => ?_
  have k1 := k0.rebase.replied at_ some' effect (of_decide_eq_true rfl) (by decide)
  have g1 := (given.after k0).after k1
  have script := out.source k0.frame k1 (k0.source given.script.1)
  have k1 := k0.join k1
  obtain ⟨cap, capAt, fits, limit⟩ := out.capacity given.bound.2.1 given.bound.2.2
  have short := deleted_length code sig
  obtain ⟨d, deep, legacy⟩ := needs.digest
  refine Served.block (digest k1.rebase needs.code user some' (at_.back back') g1.source g1.holds
    g1.indexAt.1 g1.indexAt.2) fun v ⟨at_, v0, v3, v1, v7, v6, v8⟩ => ?_
  have k2 := k1.entered at_ some'
  have g2 := given.after k2
  have same : ∀ x, Reads p H ⟨sp, depth, layout.top⟩ m x → v.mem x = m x := fun _ => k2.byte
  have cost (n : Nat) : Legacy.charge H fee n v.mem (c.vm + 8) =
      Legacy.charge H fee n m (c.vm + 8) := by
    rw [Legacy.charge, Legacy.charge, (Legacy.charge_kept (H := H) same given.tx).2.2]
  have least : H.charge (findAndDelete code (pushEncoding sig)).length ≤ Legacy.charge H fee
      (findAndDelete code (pushEncoding sig)).length m (c.vm + 8) := Nat.le_add_right _ _
  have left := k2.effect.grown.room
  refine (Legacy.calcSignatureHash_run (code := findAndDelete code (pushEncoding sig))
    (at_.enter k1.frame legacy.code (d := 240 + d) deep (by decide) (by decide)) legacy le_rfl
    { source := k1.passes at_ deep (by decide) script
      stored := k1.bytes at_ some' script out.stored
      bound := by have := given.bound.1; omega
      fits := fits
      limit := limit
      room := by omega
      parses := given.parses.deleted given.short.1 } v0 (v3.trans out.len) (v1.trans capAt) v7 v6 v8
    (g2.tx.mono fun _ => k2.lends at_ deep (by decide)) g2.sized g2.valid g2.cached
    (by rw [cost]; omega)).bind fun w ⟨back', hash, effect⟩ => ?_
  have k3 := k2.rebase.replied at_ some' effect (of_decide_eq_true rfl) (by decide)
  have g3 := g2.after k3
  have own := hash.new.owned k2.frame
  obtain ⟨d, deep, check⟩ := needs.check
  refine Served.block (submit k3.rebase needs.code user some' (at_.back back') g3.source g3.holds
    g3.cache.1 hash.len hash.room) fun x ⟨q', k, at_, x0, x3⟩ => ?_
  have k4 := k.entered at_ some'
  have left := (k2.join (k3.join k4)).effect.grown.room
  rw [cost] at left
  rw [given.tx.body same] at hash
  have at_off (off : Nat) : sp + 48 + word off = sp + word (48 + off) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have field (off : Nat) (v : Word) (mem : (48 + off, 8, v) ∈ [(48, 1, 0), (56, 8, c.key),
      (64, 8, word key.length), (72, 8, c.keyCap), (80, 8, c.der),
      (88, 8, word sig.dropLast.length), (96, 8, c.derCap), (104, 8, c.der),
      (112, 8, word sig.dropLast.length), (120, 8, c.derCap), (128, 8, w.regs 0), (136, 8, 32),
      (144, 8, 32), (160, 8, link)]) : readLE x.mem (sp + 48 + word off) 8 = v :=
    (congrArg (readLE x.mem · _) (at_off _)).trans (k4.holds (_, _, _) mem)
  refine (check x (sp + 48) key sig.dropLast (signed c code sig method index m)
    (at_.enter k.frame needs.dispatch (d := d) deep (by decide) (by decide)) (x0 ▸ g3.cache.2) x3
    { source := k4.lot at_ deep (off := 48) (n := 104) (by decide) (by decide)
      slices := ⟨c.key, word key.length, c.keyCap, c.der, word sig.dropLast.length, c.derCap,
        w.regs 0, 32, 32, ?_, k4.slice_in at_ deep (by decide) g3.keyAt,
        k4.slice_in at_ deep (by decide) g3.derAt, ?_⟩ }
    (fun nonzero => ⟨⟨(field 56 _ (by field_mem)).trans (field 32 _ (by field_mem)).symm,
      (field 64 _ (by field_mem)).trans (field 40 _ (by field_mem)).symm,
      (field 72 _ (by field_mem)).trans (field 48 _ (by field_mem)).symm⟩,
      g3.parsed (x0 ▸ nonzero)⟩)
    (legacyBody _ _ _ _).2 given.short.2
    (by rw [List.length_dropLast]; have := given.short.1; omega) (by omega)).bind
    fun y ⟨back', bit, effect⟩ => ?_
  · intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (congrArg (readLE x.mem · _) (at_off _)).trans (k4.holds (_, _, _) (by field_mem))
  · have size : (signed c code sig method index m).length = 32 := (legacyBody _ _ _ _).2
    have mine := k4.source (.owned own)
    exact {
      size := by rw [size]; rfl
      room := by rw [size]; decide
      span := by rw [size]; exact mine.reads.mono fun _ => k4.lends at_ deep (by decide)
      bytes := fun i hi => (k4.same (.owned own) i (size ▸ hi)).trans (hash.stored i hi) }
  have k5 := k.called at_ some' effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (leave (k5.forget (l' := [(160, 8, link)]) fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    field_mem) needs.code user back (at_.back back'))
    fun z ⟨run, z0, mem_⟩ => .done ⟨run, by rw [z0, bit], ?_⟩
  rw [mem_]
  have last := (k2.join (k3.join k5)).forget (l' := [(160, 8, link)]) fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    field_mem
  exact last.weaken (by rw [cost]; omega)

/-- Every run of the method returns the ECDSA verdict over the legacy
signature hash, with any signature cache that the contract of CheckSignature in
the needs allows. The script code must parse, as btcd's engine checks before it
runs a script. -/
theorem verify_run (enter : GoEnter p H depth 16 here btcdAMD64BaseSigVerifierVerify I start s)
    (needs : Needs p lib H d fee fee' I start C) (deep : 160 + d ≤ depth) (at_ : s.regs 0 = ptr)
    (given : Given p H ⟨s.regs 4, depth, 16⟩ s.mem ptr c code sig key method index C)
    (room : charge H fee fee' c code sig s.mem ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      (t.regs 0).truncate 8 =
        Ecdsa.verdict key sig.dropLast (signed c code sig method index s.mem) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 8)]
        (charge H fee fee' c code sig s.mem) s.mem t.mem) s := by
  have low : layout.frame ≤ depth := (Nat.le_add_right 160 d).trans deep
  have kept := Kept.opening (L := layout) (d := d) enter deep (by decide)
  have top : s.regs 4 - word 160 + word 160 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 160 + word 168 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 160 + word 160) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have inner := given.within enter.frame deep (show 160 + 8 + 8 ≤ 160 + 16 by decide)
  exact (body_run needs kept run at_ inner enter.canonical room).mono fun t ⟨run, bit, k⟩ =>
    ⟨by rwa [up] at run, bit, Kept.close enter k low⟩

/-- When the memory holds the spending transaction and the last signature byte
is the hash type, the verdict is the signature check of the Script rules. -/
theorem verdict_checkEcdsa {ctx : Script.SpendContext} (last : sig.getLast? = some method)
    (tx : body m (c.vm + 8) = ctx.tx.body) (at_ : index = ctx.index) :
    Ecdsa.verdict key sig.dropLast (signed c code sig method index m) =
      if ctx.checkEcdsa sig key (Script.ecdsaScriptCode .base code sig) .base then 1 else 0 := by
  unfold Ecdsa.verdict signed Script.SpendContext.checkEcdsa
  rw [last, tx, at_]
  rfl

end BtcLean.Impl.ISA.X86.BaseVerify
