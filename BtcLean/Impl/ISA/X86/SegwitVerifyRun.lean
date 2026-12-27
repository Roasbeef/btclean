import BtcLean.Impl.ISA.X86.BaseVerifyGiven
import BtcLean.Impl.ISA.X86.EcdsaDispatch
import BtcLean.Impl.ISA.X86.SegwitDigest
import BtcLean.Impl.ISA.X86.SegwitVerifyBlocks
import BtcLean.Impl.ISA.X86.SegwitVerifyNeeds

/-!
  # The check of an ECDSA signature in a version-zero witness program on x86-64

  verifySegwitV0 hashes the transaction as BIP143 says and checks the signature
  over this hash. Unlike the method for a legacy script it leaves the signature
  in the script code.

  Checked claims:
  * Every run from the entry returns the ECDSA verdict over the BIP143
    signature hash, for every signature cache that the contract of
    CheckSignature allows. The script code must not have the form of a P2WPKH program,
    which btcd replaces with the P2PKH script.
  * In the terms of the Script rules this is the check of OP_CHECKSIG.
-/

namespace BtcLean.Impl.ISA.X86.SegwitVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Spend.TxRead (body)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.BaseVerify (Call Given)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (witnessV0Body)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link ptr : Word}
  {depth d wireFee checkFee index : Nat} {I : Word → Prop} {start m : Memory} {method : UInt8}
  {code sig key : List UInt8} {c : Call} {s : State} {ctx : SpendContext}

/-- The digest that the method checks. -/
def signed (ctx : SpendContext) (code : List UInt8) (method : UInt8) (index : Nat) : List UInt8 :=
  (witnessV0Body code ctx.amount ctx.tx.body index method.toUInt32).val

/-- What one call takes from the heap at most. -/
def charge (H : GoHeap) (wireFee checkFee : Nat) : Nat := SegwitHash.cost H wireFee + checkFee

/-- The method from its frame to the return. -/
private theorem body_run (needs : Needs p lib H depth wireFee checkFee I start C)
    (h : Kept p H layout sp g depth I start m [(176, 8, link)] 0 s.mem)
    (run : Runs here (sp + word 176) g s) (at_ : s.regs 0 = ptr)
    (given : Given p H ⟨sp, depth, layout.top⟩ m ptr c code sig key method index C)
    (engine : WitnessInputs p H ⟨sp, depth, layout.top⟩ m c.vm ctx)
    (tx : body m (c.vm + 8) = ctx.tx.body) (other : ¬WitnessScriptCode.KeyHash code)
    (back : link.toNat < 2 ^ 47) (room : charge H wireFee checkFee ≤ H.room m) :
    Served p lib (fun t => Runs link (sp + word 184) g t ∧
      (t.regs 0).truncate 8 = Ecdsa.verdict key sig.dropLast (signed ctx code method index) ∧
      Kept p H layout sp g depth I start m [(176, 8, link)] (charge H wireFee checkFee) t.mem)
      s := by
  have user := needs.user
  have some' := needs.deep
  unfold charge at room ⊢
  obtain ⟨e, deep, tools⟩ := needs.digest
  refine Served.block (digest h needs.code user some' run at_ given.source given.holds engine
    given.indexAt) fun t ⟨q, k, at_, passes⟩ => ?_
  have k0 := k.entered at_ some'
  have g0 := given.after k0
  have e0 := engine.after given.tx k0
  have same : ∀ x, Reads p H ⟨sp, depth, layout.top⟩ m x → t.mem x = m x := fun _ => k0.byte
  have lends {x : Word} (r : Reads p H ⟨sp, depth, layout.top⟩ t.mem x) :
      Reads p H ⟨t.regs 4, 600 + e, 72⟩ t.mem x := k0.lends at_ deep (by decide) r
  have left := k0.effect.grown.room
  have cap := given.bound
  have load {b : Word} (source : Source p H ⟨sp, depth, layout.top⟩ m b 8) :
      readLE t.mem b 8 = readLE m b 8 := by
    have same := k0.load source 0 8 (by decide)
    rwa [BitVec.add_zero] at same
  refine (SegwitHash.digest_run (i := index) (code := code)
    (at_.enter k.frame (tools.texts _ (by simp [SegwitHash.texts])) deep (by decide)
      (by decide)) tools le_rfl passes
    (k.passes at_ deep (by decide) (k.source given.script.1))
    (k.bytes at_ some' (k.source given.script.1) fun i hi =>
      (k.same given.script.1 i hi).trans (given.script.2 i hi))
    (by
      have capped : (word c.cap).toNat = c.cap := by rw [word, BitVec.toNat_ofNat]; omega
      change _ = _ ∧ _ ≤ (word c.cap).toNat ∧ (word c.cap).toNat < _ ∧ _
      rw [capped]
      exact ⟨rfl, by omega⟩)
    (g0.tx.mono fun _ => lends) g0.sized e0.lined ⟨rfl, g0.valid⟩
    ?_ other g0.cached (by omega)).bind fun w ⟨back', nil, hash, effect⟩ => ?_
  · change CachedHashes _ _ (readLE m (c.vm + 96) 8) (body t.mem (c.vm + 8))
    rw [given.tx.body same, tx, ← load engine.cache.1]
    exact e0.hashes.now (fun _ => lends) fun _ _ => rfl
  have k1 := k0.rebase.replied at_ some' effect (of_decide_eq_true rfl) (by decide)
  have g1 := g0.after k1
  have own := hash.new.owned k0.frame
  have stored := hash.stored
  dsimp only [args] at stored
  rw [given.tx.body same, tx, engine.amount.2] at stored
  obtain ⟨d, deep, check⟩ := needs.check
  refine Served.block (submit k1.rebase needs.code user some' (at_.back back') nil g1.source
    g1.holds g1.cache.1 hash.len hash.room) fun x ⟨q', k, at_, x0, x3⟩ => ?_
  have k2 := k.entered at_ some'
  have left := (k0.join (k1.join k2)).effect.grown.room
  have size : (signed ctx code method index).length = 32 := (witnessV0Body _ _ _ _ _).2
  have at_off (off : Nat) : sp + 64 + word off = sp + word (64 + off) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have field (off : Nat) (v : Word) (mem : (64 + off, 8, v) ∈ [(64, 1, 0), (72, 8, c.key),
      (80, 8, word key.length), (88, 8, c.keyCap), (96, 8, c.der),
      (104, 8, word sig.dropLast.length), (112, 8, c.derCap), (120, 8, c.der),
      (128, 8, word sig.dropLast.length), (136, 8, c.derCap), (144, 8, w.regs 0), (152, 8, 32),
      (160, 8, 32), (176, 8, link)]) : readLE x.mem (sp + 64 + word off) 8 = v :=
    (congrArg (readLE x.mem · _) (at_off _)).trans (k2.holds (_, _, _) mem)
  refine (check x (sp + 64) key sig.dropLast (signed ctx code method index)
    (at_.enter k.frame needs.dispatch (d := d) deep (by decide) (by decide)) (x0 ▸ g1.cache.2) x3
    { source := k2.lot at_ deep (off := 64) (n := 104) (by decide) (by decide)
      slices := ⟨c.key, word key.length, c.keyCap, c.der, word sig.dropLast.length, c.derCap,
        w.regs 0, 32, 32, ?_, k2.slice_in at_ deep (by decide) g1.keyAt,
        k2.slice_in at_ deep (by decide) g1.derAt, ?_⟩ }
    (fun nonzero => ⟨⟨(field 56 _ (by field_mem)).trans (field 32 _ (by field_mem)).symm,
      (field 64 _ (by field_mem)).trans (field 40 _ (by field_mem)).symm,
      (field 72 _ (by field_mem)).trans (field 48 _ (by field_mem)).symm⟩,
      g1.parsed (x0 ▸ nonzero)⟩)
    size given.short.2 (by rw [List.length_dropLast]; have := given.short.1; omega)
    (by omega)).bind fun y ⟨back', bit, effect⟩ => ?_
  · intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (congrArg (readLE x.mem · _) (at_off _)).trans (k2.holds (_, _, _) (by field_mem))
  · have mine := k2.source (.owned own)
    exact {
      size := by rw [size]; rfl
      room := by rw [size]; decide
      span := by rw [size]; exact mine.reads.mono fun _ => k2.lends at_ deep (by decide)
      bytes := fun i hi => (k2.same (.owned own) i (size ▸ hi)).trans (stored i hi) }
  have k3 := k.called at_ some' effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (leave (k3.forget (l' := [(176, 8, link)]) fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    field_mem) needs.code user back (at_.back back'))
    fun z ⟨run, z0, mem_⟩ => .done ⟨run, by rw [z0, bit], ?_⟩
  rw [mem_]
  have last := (k0.join (k1.join k3)).forget (l' := [(176, 8, link)]) fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    field_mem
  exact last.weaken (by omega)

/-- Every run of the method returns the ECDSA verdict over the BIP143 signature
hash, with any signature cache that the contract of CheckSignature in the needs
allows. -/
theorem verify_run (enter : GoEnter p H depth 16 here btcdAMD64VerifySegwitV0 I start s)
    (needs : Needs p lib H d wireFee checkFee I start C) (deep : 176 + d ≤ depth)
    (at_ : s.regs 0 = ptr)
    (given : Given p H ⟨s.regs 4, depth, 16⟩ s.mem ptr c code sig key method index C)
    (engine : WitnessInputs p H ⟨s.regs 4, depth, 16⟩ s.mem c.vm ctx)
    (tx : body s.mem (c.vm + 8) = ctx.tx.body) (other : ¬WitnessScriptCode.KeyHash code)
    (room : charge H wireFee checkFee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      (t.regs 0).truncate 8 = Ecdsa.verdict key sig.dropLast (signed ctx code method index) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 8)] (charge H wireFee checkFee) s.mem
        t.mem) s := by
  have low : layout.frame ≤ depth := (Nat.le_add_right 176 d).trans deep
  have kept := Kept.opening (L := layout) (d := d) enter deep (by decide)
  have top : s.regs 4 - word 176 + word 176 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 176 + word 184 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 176 + word 176) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have fits : 176 + 8 + 8 ≤ 176 + 16 := by decide
  exact (body_run needs kept run at_ (given.within enter.frame deep fits)
    (engine.within enter.frame deep fits) tx other enter.canonical room).mono
    fun t ⟨run, bit, k⟩ => ⟨by rwa [up] at run, bit, Kept.close enter k low⟩

/-- When the last signature byte is the hash type, the verdict is the signature
check of the Script rules. -/
theorem verdict_checkEcdsa (last : sig.getLast? = some method) :
    Ecdsa.verdict key sig.dropLast (signed ctx code method ctx.index) =
      if ctx.checkEcdsa sig key code .witnessV0 then 1 else 0 := by
  unfold Ecdsa.verdict signed Script.SpendContext.checkEcdsa
  rw [last]
  rfl

end BtcLean.Impl.ISA.X86.SegwitVerify
