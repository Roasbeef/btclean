import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.RV64.TapscriptAnnex
import BtcLean.Impl.ISA.RV64.TapscriptCheck
import BtcLean.Impl.ISA.RV64.TaprootVerify
import BtcLean.Impl.ISA.RV64.TaprootVersion

/-!
  # The btcd tapscript signature check on RV64

  The method computes the BIP341 signature hash with the BIP342 extension, with
  the option for the annex if there is one, and verifies the BIP340 signature
  over it. The proof joins the allocations, the hash function, both options and
  the dispatch of the Schnorr check.

  Checked claims:
  * The method returns true exactly if the reference has a signature hash for the
    script path and the signature verifies over it.
  * It restores the platform registers, and it changes only its own stack, one
    argument slot and new objects.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

set_option maxRecDepth 32768

/-- The code, the constants and the services of verifyTapscript. -/
structure ScriptTools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (I : Word → Prop) (start : Memory) (e fee most : Nat) : Prop where
  /-- The parts that the key path verifier also needs. -/
  verify : VerifierTools p lib H depth I start e fee most
  /-- The method and its two closures. -/
  texts : ∀ t ∈ [scriptText, annexed true,
    (btcdRV64ScriptPathWithVersionBase, btcdRV64ScriptPathWithVersion)], Linked p I start t

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link r c o o' w x sc : Word}
  {D depth e fee cost i most n : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {v : Args} {kind : UInt8} {outs : List TxOut} {tx : Tx} {key sig hash : List UInt8}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension} {os : List (Word × Nat)}

/-- The options that verifyTapscript passes. -/
def leafChoices (o o' : Word) (ext : ScriptPathExtension) (annex : Option (List UInt8)) : Choices :=
  (o, fun x => (x.1, some ext)) :: annexChoice o' annex

/-- The heap that one call of the method takes at most. -/
def scriptCost (H : GoHeap) (fee : Nat) (ext : ScriptPathExtension)
    (annex : Option (List UInt8)) : Nat :=
  H.charge 40 + H.charge 32 + totalCost H fee (annexCost H fee) (leafChoices 0 0 ext annex) + fee

/-- The options select the annex and the extension. -/
theorem leaf_picked : picked (leafChoices o o' ext annex) = (annex, some ext) := by
  cases annex <;> rfl

/-- The closure of the extension is an option of the signature hash. -/
theorem version_serves {A : StackArea} (tools : ScriptTools p lib H n I start e fee most)
    (frame : GoFrame p H A g I start m) (align : o.toNat % 8 = 0) (read : Span p.readable o 40)
    (mem : (o, 40) ∈ os)
    (holds : Holds m o (extending x (ext.codeSeparatorPosition.toBitVec.zeroExtend 64)))
    (leaf : LeafContext (fun x => p.readable x ∧ I x) start x annex ext) {low price : Nat}
    (deep : 8 ≤ low) :
    Choice p lib H low price (Among I os) m o fun x => (x.1, some ext) := by
  have first := holds (0, 8, _) (by field_mem)
  rw [show o + word 0 = o from BitVec.add_zero _] at first
  have hash := leaf.span.field 28 32 (by decide)
  exact version deep ((tools.texts _ (by simp)).widen frame) align
    (Among.span (r := (o, 40)) read mem) first (holds (8, 8, _) (by field_mem))
    (holds (16, 8, _) (by field_mem))
    (by rw [show readLE m (o + 24) 8 = 32 from holds (24, 8, _) (by field_mem)]; decide)
    (holds (32, 4, _) (by field_mem)) (hash.mono fun _ h => ⟨h.1, .inl h.2⟩)
    ((frame.argument (len := 32) (hash.mono fun _ h => h.2)).trans leaf.leaf) leaf.version
    ⟨tools.verify.quiet.1.mono fun _ h => ⟨h.1, .inl h.2⟩,
      (frame.read (tools.verify.quiet.1.mono fun _ h => h.2)).trans tools.verify.quiet.2⟩

/-- The conclusion for the frame of the method. -/
def Concludes (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (cost : Nat) (answer : Bool) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + 264 ∧ t.regs 27 = g ∧
    t.regs 10 &&& 0xff = (if answer then 1 else 0) ∧
    GoLocals writerAssert p H ⟨sp, depth, 280⟩ g I start first scriptArea [] cost t.mem

/-- The words of the check are known words of the method. -/
private theorem described {d : Word} :
    ∀ f ∈ checkFields 160 start c d ++ wholeFields 160 start c,
      f ∈ describing start c d ++ holding link r := by
  intro f mem
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    Nat.reduceAdd] at mem ⊢
  tauto

/-- After the signature hash the method checks the signature. -/
private theorem checkLeaf {d : Word} (tools : ScriptTools p lib H (depth - 192) I start e fee most)
    (h : InScript p H sp g depth I start first (script + 298) (holding link r) cost s)
    (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (a : s.regs 10 = d ∧ s.regs 11 = 32 ∧ s.regs 12 = 32 ∧ s.regs 13 = 0)
    (own : GoOwned p H ⟨sp, depth, 280⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : e + 104 ≤ depth) (even : link &&& ~~~1 = link)
    (cache : SigCache.TapCache p lib H e most fee I start sc)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room first) :
    Served p lib (Concludes p H sp g link depth I start first (cost + fee)
      (Secp256k1.Schnorr.verify key hash sig)) s := by
  have code := tools.texts scriptText (by simp)
  refine .block (scriptKey code h.restart a.2.2.2 base record)
    fun t ⟨ht, t10, t11, t12, t5, t6⟩ => ?_
  refine .block (scriptRecord code ht
    ⟨t10.trans a.1, t11.trans a.2.1, t12.trans a.2.2.1, t5, t6⟩ base record)
    fun u ⟨hu, u1, u10, u11⟩ => ?_
  have effect := hu.locals.effect
  refine ((h.resume hu).checked (off := 160) tools.verify record cache u1 (by decide) u10 u11
    described (own.after effect.grown) ((effect.argument (len := 32) own.safe (own.parts
      (rs := scriptArea) h.locals.frame (of_decide_eq_true rfl))).trans bytes) size deep (by decide)
    (by decide) short room).bind fun w ⟨hw, bit⟩ => ?_
  refine RV64.Served.block (scriptLeave code hw (by field_mem) even)
    fun y ⟨ypc, y2, y27, y10, ym⟩ => .done ⟨ypc, y2, y27, by rw [y10, bit], ?_⟩
  rw [ym]
  exact hw.locals.forget (List.forall_mem_nil _)

/-- With its table of options the method returns the verdict. -/
private theorem scriptHash (tools : ScriptTools p lib H (depth - 192) I start e fee most)
    (h : InScript p H sp g depth I start first (script + 262)
      ((136, 8, w) :: (128, 8, o) :: holding link r) cost s)
    (regs : s.regs 5 = r ∧ s.regs 6 = word (leafChoices o w ext annex).length ∧
      s.regs 17 = sp + 128)
    (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (leaf : LeafContext (fun x => p.readable x ∧ I x) start x annex ext)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (one : o.toNat % 8 = 0 ∧ GoOwned p H ⟨sp, depth, 280⟩ I o 40 s.mem)
    (extends_ : Holds s.mem o (extending x (ext.codeSeparatorPosition.toBitVec.zeroExtend 64)))
    (two : ∀ a, annex = some a → w.toNat % 8 = 0 ∧ GoOwned p H ⟨sp, depth, 280⟩ I w 32 s.mem ∧
      Holds s.mem w (annexing (readLE start x 8) (readLE start (x + 8) 8)
        (readLE start (x + 16) 8)))
    (long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
    (deep : 8 ≤ e ∧ e + 280 ≤ depth) (even : link &&& ~~~1 = link)
    (cache : SigCache.TapCache p lib H e most fee I start sc)
    (short : key.length ≤ most ∧ sig.length ≤ most)
    (room : cost + totalCost H fee (annexCost H fee) (leafChoices o w ext annex) + fee ≤
      H.room first) :
    Served p lib (Concludes p H sp g link depth I start first
      (cost + totalCost H fee (annexCost H fee) (leafChoices o w ext annex) + fee)
      (verdict outs tx i kind annex key sig (some ext))) s := by
  have code := tools.texts scriptText (by simp)
  refine .block (scriptCall code h.restart regs base record) fun t ⟨ht, t1, passes⟩ => ?_
  have inner : ∀ r ∈ scriptArea, r.1 + r.2 ≤ 280 := by decide
  have version := h.fields ht one.2 extends_ (of_decide_eq_true rfl) inner
  have second (a) (some : annex = some a) := h.fields ht (two a some).2.1 (two a some).2.2
    (of_decide_eq_true rfl) inner
  have ht := h.resume ht
  have frame := ht.locals.frame
  obtain ⟨more, chosen⟩ : ∃ more : List (Word × Nat),
      more = annex.elim [] fun _ => [(w, 32)] := ⟨_, rfl⟩
  have cells : Span p.readable (sp + 128) 16 := frame.held.high frame.held.read
    (off := 128) (n := 16) (by change 128 + 16 ≤ 280; decide)
  have line : (sp + 128).toNat % 8 = 0 := by
    have base := frame.aligned
    dsimp only at base
    rw [BitVec.toNat_add]
    change (sp.toNat + 128) % 2 ^ 64 % 8 = 0
    omega
  have offers : Offers p lib H (e + 88) (annexCost H fee)
      (Among I ((sp + 128, 16) :: (o, 40) :: more)) t.mem (sp + 128)
      (leafChoices o w ext annex) := by
    have entry1 : readLE t.mem (sp + 128) 8 = o := ht.know (128, 8, o) (by field_mem)
    have entry2 : readLE t.mem (sp + 136) 8 = w := ht.know (136, 8, w) (by field_mem)
    have table := Among.span (I := I) (r := (sp + 128, 16)) cells
      (List.mem_cons_self (l := (o, 40) :: more))
    have first : Choice p lib H (e + 88) (annexCost H fee)
        (Among I ((sp + 128, 16) :: (o, 40) :: more)) t.mem o fun x => (x.1, some ext) :=
      version_serves tools frame one.1 version.1.read (.tail _ (.head _)) version.2 leaf (by omega)
    cases annex with
    | none =>
      exact {
        aligned := line
        table := ⟨by
            have := table.1
            simp only [leafChoices, annexChoice, List.length_cons, List.length_nil] at this ⊢
            omega,
          fun j hj => table.2 j (hj.trans (by decide : 8 * 1 < 16))⟩
        entry := fun j hj => by
          obtain rfl : j = 0 := by simpa [leafChoices, annexChoice] using hj
          rw [show sp + 128 + word (8 * 0) = sp + 128 from BitVec.add_zero _]
          exact entry1
        serves := fun x mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact first }
    | some a =>
      obtain ⟨owned, holds⟩ := second a rfl
      have start := holds (0, 8, _) (by field_mem)
      rw [show w + word 0 = w from BitVec.add_zero _] at start
      exact {
        aligned := line
        table := table
        entry := fun j hj => by
          have : j < 2 := hj
          obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · rw [show sp + 128 + word (8 * 0) = sp + 128 from BitVec.add_zero _]
            exact entry1
          rw [BitVec.add_assoc]
          exact entry2
        serves := fun x mem => by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact first
          obtain rfl := List.mem_singleton.mp mem
          exact annex_serves (script := true) tools.verify (tools.texts _ (by simp)) frame deep.1
            (two a rfl).1 owned.read (by simp [chosen]) start (holds (8, 8, _) (by field_mem))
            (holds (16, 8, _) (by field_mem)) (holds (24, 8, _) (by field_mem))
            (leaf.annex a rfl).2 (long a rfl) }
  refine (ht.hashed (l' := holding link r) tools.verify.hash given body_ (fun r mem => ?_) offers
    passes t1 (by decide) (by omega) (by omega) (fun _ mem => .tail _ (.tail _ mem))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)).bind fun u ⟨hu, answer⟩ => ?_
  · simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact Source.slot frame (Nat.le_refl _) (by decide : 88 ≤ 128) (by decide : 128 + 16 ≤ 280)
    · exact (Source.owned version.1).enter frame (Nat.le_refl _) (by change 88 ≤ 280; decide)
    cases annex with
    | none => cases chosen ▸ mem
    | some a =>
      obtain rfl := List.mem_singleton.mp (chosen ▸ mem)
      exact (Source.owned (second a rfl).1).enter frame (Nat.le_refl _)
        (by change 88 ≤ 280; decide)
  rw [leaf_picked] at answer
  unfold verdict
  revert answer
  cases Script.Sighash.taproot outs tx i kind annex (some ext) with
  | none =>
    intro ⟨_, _, _, u13⟩
    refine RV64.Served.block (scriptFail code hu u13 (by field_mem) even)
      fun y ⟨ypc, y2, y27, y10, ym⟩ => .done ⟨ypc, y2, y27, by rw [y10]; rfl, ?_⟩
    rw [ym]
    exact (hu.locals.forget fun _ no => by cases no).weaken (by omega)
  | some hash =>
    intro ⟨d, u10, u11, u12, u13, _, mine, _, bytes⟩
    exact checkLeaf tools hu base record ⟨u10, u11, u12, u13⟩ mine bytes hash.2 (by omega) even
      cache short room

/-- verifyTapscript returns true exactly if the signature verifies over the
signature hash of the leaf. -/
theorem scriptRun (tools : ScriptTools p lib H (D - 456) I s.mem e fee most)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) s.mem (s.regs 10) annex ext)
    (record : VerifierWith (fun x => p.readable x ∧ I x) s.mem (s.regs 10 + 120) v key sig annex sc)
    (given : Given p I s.mem v kind i outs most) (body_ : tx.body = TxRead.body s.mem v.tx)
    (long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
    (cache : SigCache.TapCache p lib H e most fee I s.mem sc)
    (short : key.length ≤ most ∧ sig.length ≤ most) (pc : s.pc = script)
    (frame : GoFrame p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 544 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (room : scriptCost H fee ext annex ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      t.regs 10 &&& 0xff = (if verdict outs tx i kind annex key sig (some ext) then 1 else 0) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 8)] (scriptCost H fee ext annex) s.mem
        t.mem) s := by
  have code := tools.texts scriptText (by simp)
  have quiet := tools.verify.quiet
  have empty : GoLocals writerAssert p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem [(8, 8)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have depth : D - 456 = D - 264 - 192 := by omega
  rw [depth] at tools
  have base := tools.verify.hash
  have context : LeafContext _ s.mem (contextAt s.mem (s.regs 10)) annex ext := leaf.2.2.2.2
  unfold scriptCost at room ⊢
  have same (o o' : Word) : totalCost H fee (annexCost H fee) (leafChoices o o' ext annex) =
      totalCost H fee (annexCost H fee) (leafChoices 0 0 ext annex) := by
    unfold totalCost
    cases annex <;> rfl
  refine Served.mono (post := Concludes p H (s.regs 2 - word 264) (s.regs 27) (s.regs 1) (D - 264) I
    s.mem s.mem (H.charge 40 + H.charge 32 +
      totalCost H fee (annexCost H fee) (leafChoices 0 0 ext annex) + fee)
    (verdict outs tx i kind annex key sig (some ext))) ?_
    fun t ⟨tpc, t2, t27, bit, locals⟩ => ⟨⟨tpc, ?_, t27⟩, bit, ?_⟩
  · refine RV64.Served.block (scriptEnter code empty (by omega) pc rfl rfl rfl rfl leaf)
      fun t ⟨ht, t1, t10⟩ => ?_
    refine ht.make base.texts .version (base.types .version) base.makes (by omega) t1 (by decide)
      t10 (of_decide_eq_true rfl) (by change 0 + H.charge 40 ≤ _; omega)
      fun t o t10 align own _ _ _ ht => ?_
    refine RV64.Served.block (scriptVersion code ht t10 own (align rfl) quiet leaf)
      fun u ⟨hu, holds, grown, plain, more⟩ => ?_
    have one := (own _ (.head _)).1.after grown
    cases annex with
    | none =>
      have zero := context.plain rfl
      rw [ite_eq_left zero] at hu
      have known := hu.locals.known 136 (by change 136 + 32 ≤ 280; decide)
      refine (scriptHash (w := words u.mem (s.regs 2 - word 264 + word 136) 0) (ext := ext)
        (annex := none) tools ⟨hu.pc, hu.stack, hu.thread, known.forget fun f mem => ?_⟩
        (plain zero) rfl record context given body_ ⟨align rfl, one⟩ holds
        (fun _ no => by cases no) (fun _ no => by cases no)
        ⟨deep.1, by omega⟩ even cache short (by
          rw [same]; change 0 + H.charge 40 + _ + _ ≤ _; omega)).mono
        fun w ⟨a, b, c, d, locals⟩ => ⟨a, b, c, d, locals.weaken (by
          rw [same]; change 0 + H.charge 40 + _ + _ ≤ _; omega)⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      exact List.mem_append_right _ mem
    | some a =>
      have full := (context.annex a rfl).1
      rw [ite_eq_right full] at hu
      refine RV64.Served.block (scriptAsk code hu.restart (more full).1 (more full).2 context)
        fun t ⟨ht, t1, t10⟩ => ?_
      refine ht.make base.texts .annex (base.types .annex) base.makes (by omega) t1 (by decide)
        t10 (of_decide_eq_true rfl) (by
          have := hu.locals.effect.grown.room
          change 0 + H.charge 32 ≤ _
          change _ ≤ _ + (0 + H.charge 40) at this
          omega) fun t o' t10 align' own' _ _ _ ht => ?_
      refine RV64.Served.block (scriptAnnex code ht t10 own' (align' rfl) quiet)
        fun w ⟨hw, holds', grown', regs⟩ => ?_
      have kept := hu.fields hw one holds (of_decide_eq_true rfl) (by decide)
      refine (scriptHash (ext := ext) (annex := some a) tools (hu.follow hw)
        regs rfl record context given body_ ⟨align rfl, kept.1⟩ kept.2
        (fun b eq => ⟨align' rfl, (own' _ (.head _)).1.after grown', holds'⟩) long
        ⟨deep.1, by omega⟩ even cache short (by
          rw [same]; change 0 + H.charge 40 + (0 + H.charge 32) + _ + _ ≤ _; omega)).mono
        fun w ⟨a, b, c, d, locals⟩ => ⟨a, b, c, d, locals.weaken (by
          rw [same]; change 0 + H.charge 40 + (0 + H.charge 32) + _ + _ ≤ _; omega)⟩
  · rw [t2]
    exact BitVec.sub_add_cancel _ _
  exact (GoLocals.higher (k := 264) (a := ⟨s.regs 2, D, 16⟩) (area := [(8, 8)]) (l := []) locals
    frame (by dsimp only; omega)).effect

end BtcLean.Impl.ISA.RV64.Taproot
