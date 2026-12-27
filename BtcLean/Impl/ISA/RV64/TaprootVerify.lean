import BtcLean.Impl.ISA.RV64.TaprootCall
import BtcLean.Impl.ISA.RV64.TaprootVerifyCheck
import BtcLean.Impl.ISA.RV64.TreeSteps

/-!
  # The Verify method of the btcd Taproot verifier on RV64

  The method computes the BIP341 signature hash for the key path, with the
  option for the annex if there is one, and verifies the BIP340 signature over
  it. The proof joins the hash function, the option and the dispatch of the
  Schnorr check.

  Checked claims:
  * The method returns true exactly if the reference has a signature hash and
    the signature verifies over it.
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
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link c d list : Word}
  {D depth e fee cost i most low price : Nat} {I : Word → Prop} {start : Memory} {s t : State}
  {v : Args} {kind : UInt8} {outs : List TxOut} {cs : Choices} {tx : Tx} {l : Fields}
  {key sig hash : List UInt8} {annex : Option (List UInt8)} {os : List (Word × Nat)} {sc : Word}

/-- The conclusion for the frame of the method. -/
def Finishes (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (cost : Nat) (answer : Bool) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + 248 ∧ t.regs 27 = g ∧
    t.regs 10 &&& 0xff = (if answer then 1 else 0) ∧
    GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea [] cost t.mem

/-- The words of the check are known words of the method. -/
private theorem described :
    ∀ f ∈ checkFields 144 start c d ++ wholeFields 144 start c,
      f ∈ checking start c d ++ kept link c := by
  intro f mem
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    Nat.reduceAdd] at mem ⊢
  tauto

/-- After the signature hash the method checks the signature. -/
private theorem checkHash (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (method + 200) (kept link c) cost s)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (a : s.regs 10 = d ∧ s.regs 11 = 32 ∧ s.regs 12 = 32 ∧ s.regs 13 = 0)
    (own : GoOwned p H ⟨sp, depth, 264⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : e + 104 ≤ depth) (even : link &&& ~~~1 = link)
    (cache : SigCache.TapCache p lib H e most fee I start sc)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start (cost + fee)
      (Secp256k1.Schnorr.verify key hash sig)) s := by
  have code := tools.texts (method, btcdRV64TaprootSigVerifierVerify) (by simp)
  refine .block (methodRecord h.restart code a record) fun t ⟨ht, t1, t10, t11⟩ => ?_
  have effect := ht.locals.effect
  refine ((h.resume ht).checked (off := 144) tools record cache t1 (by decide) t10 t11 described
    (own.after effect.grown) ((effect.argument (len := 32) own.safe (own.parts (rs := methodArea)
      h.locals.frame (of_decide_eq_true rfl))).trans bytes) size deep (by decide) (by decide) short
    room).bind fun u ⟨hu, bit⟩ => ?_
  refine RV64.Served.block (methodLeave hu code (by field_mem) even)
    fun w ⟨wpc, w2, w27, w10, wm⟩ => .done ⟨wpc, w2, w27, by rw [w10, bit], ?_⟩
  rw [wm]
  exact hu.locals.forget (List.forall_mem_nil _)

/-- The method computes the signature hash and returns the verdict. -/
private theorem hashed (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start here (kept link c) cost s)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (own : ∀ r ∈ os, Source p H ⟨sp, depth, 88⟩ s.mem r.1 r.2)
    (offers : Offers p lib H low price (Among I os) s.mem list cs)
    (choice : (picked cs).1 = annex ∧ (picked cs).2 = none)
    (passes : Passes v list (word cs.length) s.regs) (ret : s.regs 1 = method + 200)
    (deep : e + 256 ≤ depth ∧ low + 192 ≤ depth) (even : link &&& ~~~1 = link)
    (cache : SigCache.TapCache p lib H e most fee I start sc)
    (short : key.length ≤ most ∧ sig.length ≤ most)
    (room : cost + totalCost H fee price cs + fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start (cost + totalCost H fee price cs + fee)
      (verdict outs tx i kind annex key sig)) s := by
  have code := tools.texts (method, btcdRV64TaprootSigVerifierVerify) (by simp)
  refine (h.hashed (l' := kept link c) tools.hash given body_ own offers passes ret (by decide) deep
    (by omega) (fun _ mem => mem) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by decide)).bind fun t ⟨ht, answer⟩ => ?_
  rw [choice.1, choice.2] at answer
  unfold verdict
  revert answer
  cases Script.Sighash.taproot outs tx i kind annex none with
  | none =>
    intro ⟨_, _, _, t13⟩
    refine RV64.Served.block (methodFail ht code t13 (by field_mem) even)
      fun w ⟨wpc, w2, w27, w10, wm⟩ => .done ⟨wpc, w2, w27, by rw [w10]; rfl, ?_⟩
    rw [wm]
    exact (ht.locals.forget fun _ no => by cases no).weaken (by omega)
  | some hash =>
    intro ⟨d, t10, t11, t12, t13, _, mine, _, bytes⟩
    exact checkHash tools ht record ⟨t10, t11, t12, t13⟩ mine bytes hash.2 (by omega) even cache
      short room

/-- The option that the method passes for an annex. -/
def annexChoice (o : Word) (annex : Option (List UInt8)) : Choices :=
  match annex with
  | some annex => [(o, fun x => (some annex, x.2))]
  | none => []

/-- The heap that one call of the method takes at most. -/
def verifyCost (H : GoHeap) (fee : Nat) (annex : Option (List UInt8)) : Nat :=
  H.charge 32 + totalCost H fee (annexCost H fee) (annexChoice 0 annex) + fee

/-- The closure in the new object is an option of the signature hash. -/
private theorem offer {annex : List UInt8} {ptr len cap o : Word} {m : Memory} {l : Fields}
    (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (frame : GoFrame p H ⟨sp, depth, 264⟩ g I start m) (slot : Holds m sp ((112, 8, o) :: l))
    (own : GoOwned p H ⟨sp, depth, 264⟩ I o 32 m)
    (holds : Holds m o (closure (readLE start ptr 8) len cap)) (deep : 8 ≤ e)
    (align : o.toNat % 8 = 0) (size : len = readLE start (ptr + 8) 8)
    (room : cap = readLE start (ptr + 16) 8)
    (slice : SliceAt (fun x => p.readable x ∧ I x) start ptr annex)
    (long : (Script.Sighash.serializeScriptCode annex).length ≤ most) :
    Offers p lib H (e + 88) (annexCost H fee) (Among I [(sp + 112, 8), (o, 32)]) m
      (sp + 112) [(o, fun x => (some annex, x.2))] := by
  have base := frame.aligned
  have cell : Span p.readable (sp + 112) 8 := frame.held.high frame.held.read
    (off := 112) (n := 8) (by change 112 + 8 ≤ 264; decide)
  have first : readLE m o 8 = btcdRV64KeyPathWithAnnexBase := by
    have := holds (0, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
    rwa [show o + word 0 = o from BitVec.add_zero _] at this
  exact {
    aligned := by
      dsimp only at base
      rw [BitVec.toNat_add]
      change (sp.toNat + 112) % 2 ^ 64 % 8 = 0
      omega
    table := Among.span (r := (sp + 112, 8)) cell (.head _)
    entry := fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      rw [show sp + 112 + word (8 * 0) = sp + 112 from BitVec.add_zero _]
      exact slot (112, 8, o) (.head _)
    serves := fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact annex_serves (script := false) tools (tools.texts _ (by simp)) frame deep align
        own.read (.tail _ (.head _)) first (holds (8, 8, _) (by field_mem))
        ((holds (16, 8, _) (by field_mem)).trans size)
        ((holds (24, 8, _) (by field_mem)).trans room) slice long }

/-- With an annex the method makes the option and computes the hash with it. -/
private theorem withAnnex {annex : List UInt8}
    (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (method + 54) (kept link c) 0 s)
    (at_ : s.regs 5 = readLE start (c + 112) 8) (arg : s.regs 10 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig (some annex) sc)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (long : (Script.Sighash.serializeScriptCode annex).length ≤ most)
    (small : 8 ≤ e) (deep : e + 280 ≤ depth) (even : link &&& ~~~1 = link)
    (cache : SigCache.TapCache p lib H e most fee I start sc)
    (short : key.length ≤ most ∧ sig.length ≤ most)
    (room : H.charge 32 + totalCost H fee (annexCost H fee) [(0, fun x => (some annex, x.2))] +
      fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start
      (H.charge 32 + totalCost H fee (annexCost H fee) [(0, fun x => (some annex, x.2))] + fee)
      (verdict outs tx i kind (some annex) key sig)) s := by
  have code := tools.texts (method, btcdRV64TaprootSigVerifierVerify) (by simp)
  refine .block (methodAsk h code arg at_ record) fun t ⟨ht, t1, t10⟩ => ?_
  refine ht.make tools.hash.texts .annex (tools.hash.types .annex) tools.hash.makes (by omega) t1
    (by decide) t10 (of_decide_eq_true rfl) (by change 0 + H.charge 32 ≤ _; omega)
    fun t o t10 align fresh free zero effect ht => ?_
  refine .block (methodFill ht code t10 fresh (align rfl) tools.quiet record)
    fun u ⟨hu, u1, passes, holds, grown⟩ => ?_
  have frame := hu.locals.frame
  have own := (fresh _ (.head _)).1.after grown
  have offers := offer tools frame hu.locals.holds own holds small (align rfl)
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (record.annex annex rfl).2 long
  have base : InMethod p H sp g depth I start start here (kept link c) (0 + H.charge 32) u :=
    ⟨hu.pc, hu.stack, hu.thread, hu.locals.forget fun _ => .tail _⟩
  refine (hashed (low := e + 88) tools base record given body_ (fun r mem => ?_) offers ⟨rfl, rfl⟩
    passes u1 (by omega) even cache short (by
      unfold totalCost at room ⊢
      simp only [List.length_singleton] at room ⊢
      omega)).mono
      fun w ⟨a, b, c, d, locals⟩ => ⟨a, b, c, d, locals.weaken (by
        unfold totalCost; simp only [List.length_singleton]; omega)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact Source.slot frame (Nat.le_refl _) (by decide : 88 ≤ 112) (by decide : 112 + 8 ≤ 264)
  exact (Source.owned own).enter frame (Nat.le_refl _) (by change 88 ≤ 264; decide)

/-- The method returns true exactly if the signature verifies over the BIP341
signature hash. -/
theorem methodRun (tools : VerifierTools p lib H (D - 440) I s.mem e fee most)
    (record : VerifierWith (fun x => p.readable x ∧ I x) s.mem (s.regs 10) v key sig annex sc)
    (given : Given p I s.mem v kind i outs most) (body_ : tx.body = TxRead.body s.mem v.tx)
    (long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
    (cache : SigCache.TapCache p lib H e most fee I s.mem sc)
    (short : key.length ≤ most ∧ sig.length ≤ most) (pc : s.pc = method)
    (frame : GoFrame p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 528 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (room : verifyCost H fee annex ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      t.regs 10 &&& 0xff = (if verdict outs tx i kind annex key sig then 1 else 0) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 8)] (verifyCost H fee annex) s.mem
        t.mem) s := by
  have code := tools.texts (method, btcdRV64TaprootSigVerifierVerify) (by simp)
  have empty : GoLocals writerAssert p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem [(8, 8)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have depth : D - 440 = D - 248 - 192 := by omega
  rw [depth] at tools
  refine Served.mono (post := Finishes p H (s.regs 2 - 248) (s.regs 27) (s.regs 1) (D - 248) I s.mem
    (verifyCost H fee annex) (verdict outs tx i kind annex key sig)) ?_
    fun t ⟨tpc, t2, t27, bit, locals⟩ => ⟨⟨tpc, ?_, t27⟩, bit, ?_⟩
  · refine RV64.Served.block (methodEnter code empty (by omega) pc rfl rfl rfl rfl record)
      fun t ⟨ht, t5, t10⟩ => ?_
    unfold verifyCost at room ⊢
    cases annex with
    | none =>
      rw [ite_eq_left (record.plain rfl)] at ht
      refine RV64.Served.block (methodPlain ht code t10 record) fun u ⟨hu, u1, passes⟩ => ?_
      refine Served.mono (hashed (os := []) (cs := []) (low := 0) (price := annexCost H fee) tools
        hu record given body_ (fun _ no => by cases no)
        ⟨rfl, ⟨by decide, fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
          fun j hj => absurd hj (Nat.not_lt_zero _), fun _ no => by cases no⟩
        ⟨rfl, rfl⟩ passes u1 (by omega) even cache short (by
          simp only [annexChoice] at room; omega))
        fun w ⟨a, b, c, d, locals⟩ => ⟨a, b, c, d, locals.weaken (by
          simp only [annexChoice]; omega)⟩
    | some annex =>
      have some := record.annex annex rfl
      rw [ite_eq_right some.1] at ht
      refine withAnnex tools ht t5 t10 record given body_ (long annex rfl) deep.1 (by omega) even
        cache short ?_
      simpa only [annexChoice] using room
  · rw [t2]
    exact BitVec.sub_add_cancel _ _
  exact (GoLocals.higher (k := 248) (a := ⟨s.regs 2, D, 16⟩) (area := [(8, 8)]) (l := []) locals
    frame (by dsimp only; omega)).effect

end BtcLean.Impl.ISA.RV64.Taproot
