import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.X86.TaprootVerify
import BtcLean.Impl.ISA.X86.TaprootVersion
import BtcLean.Impl.ISA.X86.TapscriptAnnex
import BtcLean.Impl.ISA.X86.TapscriptCheck

/-!
  # The btcd tapscript signature check on x86-64

  verifyTapscript computes the BIP341 signature hash with the BIP342 extension,
  and with the annex if there is one. Then it verifies the BIP340 signature over
  this hash. The proof joins the two options, the hash function and the Schnorr
  check.

  Checked claims:
  * The method returns true exactly if the reference has a signature hash for the
    leaf and the signature verifies over it.
  * It restores the platform registers, and it changes only its own stack, one
    argument slot and new objects.
  * Both claims hold with every signature cache in the record whose contract the
    caller gives.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
    (btcdAMD64ScriptPathWithVersionBase, btcdAMD64ScriptPathWithVersion)], Linked p I start t

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link r c o o' w x : Word}
  {D depth e fee cost i most n : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {v : Args} {kind : UInt8} {outs : List TxOut} {tx : Tx} {key sig hash : List UInt8}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension} {sc : Word} {os : List (Word × Nat)}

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
    (frame : GoFrame p H A g I start m) (read : Span p.readable o 40) (mem : (o, 40) ∈ os)
    (holds : Holds m o (extending x (ext.codeSeparatorPosition.toBitVec.zeroExtend 64)))
    (leaf : LeafContext (fun x => p.readable x ∧ I x) start x annex ext) {low price : Nat}
    (deep : 8 ≤ low) :
    Choice p lib H low price (Among I os) m o fun x => (x.1, some ext) := by
  have first := holds (0, 8, _) (by field_mem)
  rw [show o + word 0 = o from BitVec.add_zero _] at first
  have hash := leaf.span.field 28 32 (by decide)
  exact version tools.verify.hash.user deep ((tools.texts _ (by simp)).widen frame)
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
  Runs link (sp + 272) g t ∧ t.regs 0 &&& 0xff = (if answer then 1 else 0) ∧
    GoLocals writerAssert p H ⟨sp, depth, 280⟩ g I start first scriptArea [] cost t.mem

/-- The words of the check are known words of the method. -/
private theorem described {d : Word} :
    ∀ f ∈ checkFields 152 start c d ++ wholeFields 152 start c,
      f ∈ describing start c d ++ scriptHolding link r := by
  intro f mem
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    Nat.reduceAdd] at mem ⊢
  tauto

/-- After the signature hash the method checks the signature. -/
private theorem checkLeaf {d : Word} (tools : ScriptTools p lib H (depth - 192) I start e fee most)
    (h : InScript p H sp g depth I start first (Runs (script + 391) sp g)
      (scriptHolding link r) cost s)
    (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (a : s.regs 0 = d ∧ s.regs 3 = 32 ∧ s.regs 1 = 32 ∧ s.regs 7 = 0)
    (own : GoOwned p H ⟨sp, depth, 280⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : e + 128 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room first) :
    Served p lib (Concludes p H sp g link depth I start first (cost + fee)
      (Secp256k1.Schnorr.verify key hash sig)) s := by
  have user := tools.verify.hash.user
  have code := tools.texts scriptText (by simp)
  refine .block (scriptKey user code h.restart a.2.2.2 base record)
    fun t ⟨ht, t0, t3, t1, t2, t6⟩ => ?_
  refine .block (scriptRecord user code ht (by omega)
    ⟨t0.trans a.1, t3.trans a.2.1, t1.trans a.2.2.1, t2, t6⟩ base record)
    fun u ⟨hu, u0, u3⟩ => ?_
  have effect := hu.locals.effect
  refine ((h.resume hu).checkedWith (off := 152) tools.verify record cache u0 u3 described
    (own.after effect.grown) ((effect.argument (len := 32) own.safe (own.parts (rs := scriptArea)
      h.locals.frame (of_decide_eq_true rfl))).trans bytes) size deep (by decide) (by decide) short
    room).bind fun w ⟨hw, bit⟩ => ?_
  refine Served.block (scriptLeave user code hw (by field_mem) canonical)
    fun y ⟨yr, y0, ym⟩ => .done ⟨yr, by rw [y0, bit], ?_⟩
  rw [ym]
  exact hw.locals.forget (List.forall_mem_nil _)

/-- With its table of options the method returns the verdict. -/
private theorem scriptHash (tools : ScriptTools p lib H (depth - 192) I start e fee most)
    (h : InScript p H sp g depth I start first (Runs (script + 316) sp g) (tabled link r o w)
      cost s)
    (regs : s.regs 10 = r ∧ s.regs 0 = word (leafChoices o w ext annex).length ∧
      s.regs 2 = sp + 120)
    (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (leaf : LeafContext (fun x => p.readable x ∧ I x) start x annex ext)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (one : GoOwned p H ⟨sp, depth, 280⟩ I o 40 s.mem)
    (extends_ : Holds s.mem o (extending x (ext.codeSeparatorPosition.toBitVec.zeroExtend 64)))
    (two : ∀ a, annex = some a → GoOwned p H ⟨sp, depth, 280⟩ I w 32 s.mem ∧
      Holds s.mem w (annexing (readLE start x 8) (readLE start (x + 8) 8)
        (readLE start (x + 16) 8)))
    (long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
    (deep : 16 ≤ e ∧ e + 296 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (short : key.length ≤ most ∧ sig.length ≤ most)
    (room : cost + totalCost H fee (annexCost H fee) (leafChoices o w ext annex) + fee ≤
      H.room first) :
    Served p lib (Concludes p H sp g link depth I start first
      (cost + totalCost H fee (annexCost H fee) (leafChoices o w ext annex) + fee)
      (verdict outs tx i kind annex key sig (some ext))) s := by
  have user := tools.verify.hash.user
  have code := tools.texts scriptText (by simp)
  refine .block (scriptCall user code h.restart (by omega) regs base record)
    fun t ⟨ht, passes⟩ => ?_
  have inner : ∀ r ∈ scriptArea, r.1 + r.2 ≤ 280 := by decide
  have version := h.fields ht one extends_ (of_decide_eq_true rfl) inner
  have second (a) (some : annex = some a) := h.fields ht (two a some).1 (two a some).2
    (of_decide_eq_true rfl) inner
  have ht := h.resume ht
  have frame := ht.locals.frame
  obtain ⟨more, chosen⟩ : ∃ more : List (Word × Nat),
      more = annex.elim [] fun _ => [(w, 32)] := ⟨_, rfl⟩
  have cells : Span p.readable (sp + 120) 16 := frame.held.high frame.held.read
    (off := 120) (n := 16) (by change 120 + 16 ≤ 280; decide)
  have offers : Offers p lib H (e + 96) (annexCost H fee)
      (Among I ((sp + 120, 16) :: (o, 40) :: more)) t.mem (sp + 120)
      (leafChoices o w ext annex) := by
    have entry1 : readLE t.mem (sp + 120) 8 = o := ht.know (120, 8, o) (by field_mem)
    have entry2 : readLE t.mem (sp + 128) 8 = w := ht.know (128, 8, w) (by field_mem)
    have table := Among.span (I := I) (r := (sp + 120, 16)) cells
      (List.mem_cons_self (l := (o, 40) :: more))
    have first : Choice p lib H (e + 96) (annexCost H fee)
        (Among I ((sp + 120, 16) :: (o, 40) :: more)) t.mem o fun x => (x.1, some ext) :=
      version_serves tools frame version.1.read (.tail _ (.head _)) version.2 leaf (by omega)
    cases annex with
    | none =>
      exact {
        table := ⟨by
            have := table.1
            simp only [leafChoices, annexChoice, List.length_cons, List.length_nil] at this ⊢
            omega,
          fun j hj => table.2 j (hj.trans (by decide : 8 * 1 < 16))⟩
        entry := fun j hj => by
          obtain rfl : j = 0 := by simpa [leafChoices, annexChoice] using hj
          rw [show sp + 120 + word (8 * 0) = sp + 120 from BitVec.add_zero _]
          exact entry1
        serves := fun x mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact first }
    | some a =>
      obtain ⟨owned, holds⟩ := second a rfl
      have start := holds (0, 8, _) (by field_mem)
      rw [show w + word 0 = w from BitVec.add_zero _] at start
      exact {
        table := table
        entry := fun j hj => by
          have : j < 2 := hj
          obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · rw [show sp + 120 + word (8 * 0) = sp + 120 from BitVec.add_zero _]
            exact entry1
          rw [BitVec.add_assoc]
          exact entry2
        serves := fun x mem => by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact first
          obtain rfl := List.mem_singleton.mp mem
          exact annex_serves (script := true) tools.verify (tools.texts _ (by simp)) frame deep.1
            owned.read (by simp [chosen]) start (holds (8, 8, _) (by field_mem))
            (holds (16, 8, _) (by field_mem)) (holds (24, 8, _) (by field_mem))
            (leaf.annex a rfl).2 (long a rfl) }
  refine (ht.hashed (l' := scriptHolding link r) tools.verify.hash given body_
    (fun r mem => ?_) offers
    passes ⟨by field_mem, by field_mem⟩ (by omega) (by omega)
    (fun _ mem => .tail _ (.tail _ (.tail _ (.tail _ mem)))) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (by decide)).bind fun u ⟨hu, answer⟩ => ?_
  · simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact ht.run.slot (k := 80) (off := 120) (n := 16) frame (by omega) (by decide) (by decide)
    · exact ht.run.source frame (by omega) (by decide) (.owned version.1)
    cases annex with
    | none => cases chosen ▸ mem
    | some a =>
      obtain rfl := List.mem_singleton.mp (chosen ▸ mem)
      exact ht.run.source frame (by omega) (by decide) (.owned (second a rfl).1)
  rw [leaf_picked] at answer
  unfold verdict
  revert answer
  cases Script.Sighash.taproot outs tx i kind annex (some ext) with
  | none =>
    intro ⟨_, _, _, u7⟩
    refine Served.block (scriptFail user code hu u7 (by field_mem) canonical)
      fun y ⟨yr, y0, ym⟩ => .done ⟨yr, by rw [y0]; rfl, ?_⟩
    rw [ym]
    exact (hu.locals.forget fun _ no => by cases no).weaken (by omega)
  | some hash =>
    intro ⟨d, u0, u3, u1, u7, _, mine, _, bytes⟩
    exact checkLeaf tools hu base record cache ⟨u0, u3, u1, u7⟩ mine bytes hash.2 (by omega)
      canonical short room

/-- verifyTapscript returns true exactly if the signature verifies over the
signature hash of the leaf. -/
theorem scriptRun (tools : ScriptTools p lib H (D - 464) I s.mem e fee most)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) s.mem (s.regs 0) annex ext)
    (record : VerifierWith (fun x => p.readable x ∧ I x) s.mem (s.regs 0 + 120) v key sig annex sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I s.mem sc)
    (given : Given p I s.mem v kind i outs most) (body_ : tx.body = TxRead.body s.mem v.tx)
    (long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
    (short : key.length ≤ most ∧ sig.length ≤ most) (call : Calls script link S g s)
    (frame : GoFrame p H ⟨S, D, 8⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 16 ≤ e ∧ e + 568 ≤ D) (room : scriptCost H fee ext annex ≤ H.room s.mem) :
    Served p lib (fun t => Runs link S g t ∧
      t.regs 0 &&& 0xff = (if verdict outs tx i kind annex key sig (some ext) then 1 else 0) ∧
      GoEffect p writerAssert H S [(S, 8)] (scriptCost H fee ext annex) s.mem t.mem) s := by
  have user := tools.verify.hash.user
  have code := tools.texts scriptText (by simp)
  have quiet := tools.verify.quiet
  have empty : GoLocals writerAssert p H ⟨S, D, 8⟩ g I s.mem s.mem [(0, 8)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have depth : D - 464 = D - 272 - 192 := by omega
  rw [depth] at tools
  have base := tools.verify.hash
  have context : LeafContext _ s.mem (contextAt s.mem (s.regs 0)) annex ext := leaf.2.2.2.2
  unfold scriptCost at room ⊢
  have same (o o' : Word) : totalCost H fee (annexCost H fee) (leafChoices o o' ext annex) =
      totalCost H fee (annexCost H fee) (leafChoices 0 0 ext annex) := by
    unfold totalCost
    cases annex <;> rfl
  refine Served.mono (post := Concludes p H (S - word 272) g link (D - 272) I s.mem s.mem
    (H.charge 40 + H.charge 32 +
      totalCost H fee (annexCost H fee) (leafChoices 0 0 ext annex) + fee)
    (verdict outs tx i kind annex key sig (some ext))) ?_
    fun t ⟨tr, bit, locals⟩ => ⟨?_, bit, ?_⟩
  · refine Served.block (scriptEnter user code empty (by omega) call rfl leaf) fun t ⟨ht, t0⟩ => ?_
    refine ht.make base.texts .version (base.types .version) base.makes (by omega) t0
      (of_decide_eq_true rfl) (by change 0 + H.charge 40 ≤ _; omega)
      fun t o t0 _ own _ _ _ ht => ?_
    refine Served.block (scriptVersion user code ht t0 own quiet leaf)
      fun u ⟨hu, holds, grown, u10, plain, more⟩ => ?_
    have one := (own _ (.head _)).1.after grown
    cases annex with
    | none =>
      have zero := context.plain rfl
      rw [ite_eq_left zero] at hu
      have known := hu.locals.known 128 (by change 128 + 32 ≤ 280; decide)
      refine (scriptHash (w := words u.mem (S - word 272 + word 128) 0) (ext := ext)
        (annex := none) tools ⟨hu.run, known.forget fun f mem => ?_⟩
        ⟨u10, (plain zero).1, (plain zero).2⟩ rfl record cache
        context given body_ one holds (fun _ no => by cases no) (fun _ no => by cases no)
        ⟨deep.1, by omega⟩ call.canonical short (by
          rw [same]; change 0 + H.charge 40 + _ + _ ≤ _; omega)).mono
        fun w ⟨a, b, locals⟩ => ⟨a, b, locals.weaken (by
          rw [same]; change 0 + H.charge 40 + _ + _ ≤ _; omega)⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      exact List.mem_append_right _ mem
    | some a =>
      have full := (context.annex a rfl).1
      rw [ite_eq_right full] at hu
      refine Served.block (scriptAsk user code hu.restart (by omega) (more full).1
        (more full).2 context) fun t ⟨ht, t0⟩ => ?_
      refine ht.make base.texts .annex (base.types .annex) base.makes (by omega) t0
        (of_decide_eq_true rfl) (by
          have := hu.locals.effect.grown.room
          change 0 + H.charge 32 ≤ _
          change _ ≤ _ + (0 + H.charge 40) at this
          omega) fun t o' t0 _ own' _ _ _ ht => ?_
      refine Served.block (scriptAnnex user code ht t0 own' quiet)
        fun w ⟨hw, holds', grown', w10, w0, w2⟩ => ?_
      have kept := hu.fields hw one holds (of_decide_eq_true rfl) (by decide)
      refine (scriptHash (ext := ext) (annex := some a) tools (hu.follow hw)
        ⟨w10, w0, w2⟩ rfl record cache context given body_ kept.1 kept.2
        (fun b eq => ⟨(own' _ (.head _)).1.after grown', holds'⟩) long ⟨deep.1, by omega⟩
        call.canonical short (by
          rw [same]; change 0 + H.charge 40 + (0 + H.charge 32) + _ + _ ≤ _; omega)).mono
        fun w ⟨a, b, locals⟩ => ⟨a, b, locals.weaken (by
          rw [same]; change 0 + H.charge 40 + (0 + H.charge 32) + _ + _ ≤ _; omega)⟩
  · rwa [show S - word 272 + 272 = S from BitVec.sub_add_cancel _ _] at tr
  have done : GoEffect p writerAssert H S (GoLocals.parts ⟨S, D, 8⟩ [(0, 8)]) _ s.mem t.mem :=
    (closed (k := 272) (T := 8) (area := [(0, 8)]) locals frame (by omega)).effect
  rwa [show GoLocals.parts ⟨S, D, 8⟩ [(0, 8)] = [(S, 8)] from
    congrArg (fun a => [(a, 8)]) (BitVec.add_zero S)] at done

end BtcLean.Impl.ISA.X86.Taproot
