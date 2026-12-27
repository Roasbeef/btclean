import BtcLean.Impl.ISA.X86.TaprootCall
import BtcLean.Impl.ISA.X86.TaprootVerifyCheck
import BtcLean.Impl.ISA.X86.TreeSteps

/-!
  # The Verify method of the btcd Taproot verifier on x86-64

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

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link c d list : Word}
  {D depth e fee cost i most low price : Nat} {I : Word → Prop} {start : Memory} {s t : State}
  {v : Args} {kind : UInt8} {outs : List TxOut} {cs : Choices} {tx : Tx} {l : Fields}
  {key sig hash : List UInt8} {annex : Option (List UInt8)} {os : List (Word × Nat)}
  {sc : Word}

/-- The conclusion for the frame of the method. -/
def Finishes (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (cost : Nat) (answer : Bool) (t : State) : Prop :=
  Runs link (sp + 256) g t ∧ t.regs 0 &&& 0xff = (if answer then 1 else 0) ∧
    GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea [] cost t.mem

/-- The words of the check are known words of the method. -/
private theorem described :
    ∀ f ∈ checkFields 136 start c d ++ wholeFields 136 start c,
      f ∈ checking start c d ++ kept link c := by
  intro f mem
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    Nat.reduceAdd] at mem ⊢
  tauto

/-- After the signature hash the method checks the signature. -/
private theorem checkHash (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (Runs (method + 261) sp g) (kept link c) cost s)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (a : s.regs 0 = d ∧ s.regs 3 = 32 ∧ s.regs 1 = 32 ∧ s.regs 7 = 0)
    (own : GoOwned p H ⟨sp, depth, 264⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : e + 128 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start (cost + fee)
      (Secp256k1.Schnorr.verify key hash sig)) s := by
  have user := tools.hash.user
  have code := tools.texts (method, btcdAMD64TaprootSigVerifierVerify) (by simp)
  refine .block (methodRecord user h.restart code (by omega) a record) fun t ⟨ht, t0, t3⟩ => ?_
  have effect := ht.locals.effect
  refine ((h.resume ht).checkedWith (off := 136) tools record cache t0 t3 described
    (own.after effect.grown)
    ((effect.argument (len := 32) own.safe (own.parts (rs := methodArea) h.locals.frame
      (of_decide_eq_true rfl))).trans bytes) size deep (by decide) (by decide) short room).bind
    fun u ⟨hu, bit⟩ => ?_
  refine Served.block (methodLeave user hu code (by field_mem) canonical)
    fun w ⟨wr, w0, wm⟩ => .done ⟨wr, by rw [w0, bit], ?_⟩
  rw [wm]
  exact hu.locals.forget (List.forall_mem_nil _)

/-- The method computes the signature hash and returns the verdict. -/
private theorem hashed (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (Calls here (method + 261) sp g)
      (passing list (word cs.length) link c) cost s)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (own : ∀ r ∈ os, Source p H ⟨s.regs 4, depth - 8, 88⟩ s.mem r.1 r.2)
    (offers : Offers p lib H low price (Among I os) s.mem list cs)
    (choice : (picked cs).1 = annex ∧ (picked cs).2 = none) (passes : Passes v s.regs)
    (deep : e + 272 ≤ depth ∧ low + 200 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (short : key.length ≤ most ∧ sig.length ≤ most)
    (room : cost + totalCost H fee price cs + fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start (cost + totalCost H fee price cs + fee)
      (verdict outs tx i kind annex key sig)) s := by
  have code := tools.texts (method, btcdAMD64TaprootSigVerifierVerify) (by simp)
  refine (h.hashed (l' := kept link c) tools.hash given body_ own offers passes
    ⟨by field_mem, by field_mem⟩ deep (by omega) (fun _ mem => .tail _ (.tail _ mem))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)).bind fun t ⟨ht, answer⟩ => ?_
  rw [choice.1, choice.2] at answer
  unfold verdict
  revert answer
  cases Script.Sighash.taproot outs tx i kind annex none with
  | none =>
    intro ⟨_, _, _, t7⟩
    refine Served.block (methodFail tools.hash.user ht code t7 (by field_mem) canonical)
      fun w ⟨wr, w0, wm⟩ => .done ⟨wr, by rw [w0]; rfl, ?_⟩
    rw [wm]
    exact (ht.locals.forget fun _ no => by cases no).weaken (by omega)
  | some hash =>
    intro ⟨d, t0, t3, t1, t7, _, mine, _, bytes⟩
    exact checkHash tools ht record cache ⟨t0, t3, t1, t7⟩ mine bytes hash.2 (by omega) canonical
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
    (frame : GoFrame p H ⟨sp, depth, 264⟩ g I start m) (slot : Holds m sp l)
    (one : (104, 8, o) ∈ l) (own : GoOwned p H ⟨sp, depth, 264⟩ I o 32 m)
    (holds : Holds m o (closure (readLE start ptr 8) len cap)) (deep : 16 ≤ e)
    (size : len = readLE start (ptr + 8) 8) (room : cap = readLE start (ptr + 16) 8)
    (slice : SliceAt (fun x => p.readable x ∧ I x) start ptr annex)
    (long : (Script.Sighash.serializeScriptCode annex).length ≤ most) :
    Offers p lib H (e + 96) (annexCost H fee) (Among I [(sp + 104, 8), (o, 32)]) m
      (sp + 104) [(o, fun x => (some annex, x.2))] where
  table := Among.span (r := (sp + 104, 8)) (frame.held.high frame.held.read
    (off := 104) (n := 8) (by change 104 + 8 ≤ 264; decide)) (.head _)
  entry j hj := by
    obtain rfl : j = 0 := by simpa using hj
    rw [show sp + 104 + word (8 * 0) = sp + 104 from BitVec.add_zero _]
    exact slot (104, 8, o) one
  serves x mem := by
    obtain rfl := List.mem_singleton.mp mem
    have first := holds (0, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
    rw [show o + word 0 = o from BitVec.add_zero _] at first
    exact annex_serves (script := false) tools (tools.texts _ (by simp)) frame deep own.read
      (.tail _ (.head _)) first (holds (8, 8, _) (by field_mem))
      ((holds (16, 8, _) (by field_mem)).trans size) ((holds (24, 8, _) (by field_mem)).trans room)
      slice long

/-- With an annex the method makes the option and computes the hash with it. -/
private theorem withAnnex {annex : List UInt8}
    (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (Runs (method + 54) sp g) (kept link c) 0 s)
    (at_ : s.regs 2 = readLE start (c + 112) 8) (arg : s.regs 0 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig (some annex) sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (long : (Script.Sighash.serializeScriptCode annex).length ≤ most)
    (small : 16 ≤ e) (deep : e + 296 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (short : key.length ≤ most ∧ sig.length ≤ most)
    (room : H.charge 32 + totalCost H fee (annexCost H fee) [(0, fun x => (some annex, x.2))] +
      fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start
      (H.charge 32 + totalCost H fee (annexCost H fee) [(0, fun x => (some annex, x.2))] + fee)
      (verdict outs tx i kind (some annex) key sig)) s := by
  have user := tools.hash.user
  have code := tools.texts (method, btcdAMD64TaprootSigVerifierVerify) (by simp)
  refine .block (methodAsk user h code arg (by omega) at_ record) fun t ⟨ht, t0⟩ => ?_
  refine ht.make tools.hash.texts .annex (tools.hash.types .annex) tools.hash.makes (by omega) t0
    (of_decide_eq_true rfl) (by change 0 + H.charge 32 ≤ _; omega)
    fun t o t0 align fresh free zero effect ht => ?_
  refine .block (methodFill user ht code t0 fresh (by omega) tools.quiet record)
    fun u ⟨hu, passes, holds, grown⟩ => ?_
  have frame := hu.locals.frame
  have own := (fresh _ (.head _)).1.after grown
  have offers := offer tools frame hu.locals.holds (by field_mem) own holds small
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (record.annex annex rfl).2 long
  have base : InMethod p H sp g depth I start start (Calls here (method + 261) sp g)
      (passing (sp + 104) 1 link c) (0 + H.charge 32) u :=
    hu.forget fun f mem => by
      simp only [List.mem_cons] at mem ⊢
      tauto
  refine (hashed (low := e + 96) (cs := [(o, fun x => (some annex, x.2))]) tools base record cache
    given body_ (fun r mem => ?_) offers ⟨rfl, rfl⟩ passes (by omega) canonical short (by
      unfold totalCost at room ⊢
      simp only [List.length_singleton] at room ⊢
      omega)).mono
      fun w ⟨a, b, locals⟩ => ⟨a, b, locals.weaken (by
        unfold totalCost; simp only [List.length_singleton]; omega)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact hu.run.slot (k := 80) (off := 104) (n := 8) frame (by omega) (by decide) (by decide)
  exact hu.run.source frame (by omega) (by decide) (.owned own)

/-- The method returns true exactly if the signature verifies over the BIP341
signature hash. -/
theorem methodRun (tools : VerifierTools p lib H (D - 448) I s.mem e fee most)
    (record : VerifierWith (fun x => p.readable x ∧ I x) s.mem (s.regs 0) v key sig annex sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I s.mem sc)
    (given : Given p I s.mem v kind i outs most) (body_ : tx.body = TxRead.body s.mem v.tx)
    (long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
    (short : key.length ≤ most ∧ sig.length ≤ most) (call : Calls method link S g s)
    (frame : GoFrame p H ⟨S, D, 8⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 16 ≤ e ∧ e + 552 ≤ D) (room : verifyCost H fee annex ≤ H.room s.mem) :
    Served p lib (fun t => Runs link S g t ∧
      t.regs 0 &&& 0xff = (if verdict outs tx i kind annex key sig then 1 else 0) ∧
      GoEffect p writerAssert H S [(S, 8)] (verifyCost H fee annex) s.mem t.mem) s := by
  have user := tools.hash.user
  have code := tools.texts (method, btcdAMD64TaprootSigVerifierVerify) (by simp)
  have empty : GoLocals writerAssert p H ⟨S, D, 8⟩ g I s.mem s.mem [(0, 8)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have depth : D - 448 = D - 256 - 192 := by omega
  rw [depth] at tools
  refine Served.mono (post := Finishes p H (S - word 256) g link (D - 256) I s.mem
    (verifyCost H fee annex) (verdict outs tx i kind annex key sig)) ?_
    fun t ⟨tr, bit, locals⟩ => ⟨?_, bit, ?_⟩
  · refine Served.block (methodEnter user code empty (by omega) call rfl record)
      fun t ⟨ht, t2, t0⟩ => ?_
    unfold verifyCost at room ⊢
    cases annex with
    | none =>
      rw [ite_eq_left (record.plain rfl)] at ht
      refine Served.block (methodPlain user ht code t0 (by omega) record) fun u ⟨hu, passes⟩ => ?_
      refine Served.mono (hashed (os := []) (cs := []) (low := 0) (price := annexCost H fee) tools
        hu record cache given body_ (fun _ no => by cases no)
        ⟨⟨by decide, fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
          fun j hj => absurd hj (Nat.not_lt_zero _), fun _ no => by cases no⟩
        ⟨rfl, rfl⟩ passes (by omega) call.canonical short (by
          simp only [annexChoice] at room; omega))
        fun w ⟨a, b, locals⟩ => ⟨a, b, locals.weaken (by simp only [annexChoice]; omega)⟩
    | some annex =>
      have some := record.annex annex rfl
      rw [ite_eq_right some.1] at ht
      refine withAnnex tools ht t2 t0 record cache given body_ (long annex rfl) deep.1 (by omega)
        call.canonical short ?_
      simpa only [annexChoice] using room
  · rwa [show S - word 256 + 256 = S from BitVec.sub_add_cancel _ _] at tr
  have done : GoEffect p writerAssert H S (GoLocals.parts ⟨S, D, 8⟩ [(0, 8)]) _ s.mem t.mem :=
    (closed (k := 256) (T := 8) (area := [(0, 8)]) locals frame (by omega)).effect
  rwa [show GoLocals.parts ⟨S, D, 8⟩ [(0, 8)] = [(S, 8)] from
    congrArg (fun a => [(a, 8)]) (BitVec.add_zero S)] at done

end BtcLean.Impl.ISA.X86.Taproot
