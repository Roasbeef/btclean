import BtcLean.Impl.ISA.RV64.SchnorrCheck
import BtcLean.Impl.ISA.RV64.TaprootHash
import BtcLean.Impl.ISA.RV64.TaprootVerifyCheck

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

/-- The code, the constants and the services of the method. -/
structure VerifierTools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (I : Word → Prop) (start : Memory) (e fee most : Nat) : Prop where
  /-- The signature hash. -/
  hash : Tools p lib H depth I start e fee most
  /-- The method, the closure for the annex, and the functions that they
  call. -/
  texts : ∀ t ∈ [(method, btcdRV64TaprootSigVerifierVerify), annexed false,
    (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes),
    (btcdRV64BufferBytesTrampolineBase, btcdRV64BufferBytesTrampoline),
    (btcdRV64BufferBytesBase, btcdRV64BufferBytes), (btcdRV64HashBBase, btcdRV64HashB),
    (btcdRV64CheckSignatureBase, btcdRV64CheckSignature),
    (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck),
    (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify)], Linked p I start t
  /-- The method table of a buffer. -/
  table : Constant p I start (btcdRV64WriterITabBase, btcdRV64WriterITab)
  /-- The calls of the closure. -/
  annex : AnnexCalls p lib H e most fee
  /-- The calls of the BIP340 package. -/
  schnorr : SchnorrCalls p lib H e most fee
  /-- The write barrier is off. -/
  quiet : Quiet p I start

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link c d list : Word}
  {D depth e fee cost i most low price : Nat} {I : Word → Prop} {start : Memory} {s t : State}
  {v : Args} {kind : UInt8} {outs : List TxOut} {cs : Choices} {tx : Tx} {l : Fields}
  {key sig hash : List UInt8} {annex : Option (List UInt8)} {os : List (Word × Nat)}

/-- The record in the frame of the method describes the Schnorr check. -/
theorem checking_record {m : Memory} (frame : GoFrame p H ⟨sp, depth, 264⟩ g I start m)
    (holds : Holds m sp (checking start c d))
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex)
    (own : Span p.readable d 32) (bytes : ShaReply.argument m d 32 = hash)
    (size : hash.length = 32) :
    SchnorrRecord (fun x => p.readable x ∧ Among I [(sp + 144, 104), (d, 32)] x) m (sp + 144)
      key sig hash := by
  have same : ∀ x, (p.readable x ∧ I x) → m x = start x := fun x h => frame.same x h.2
  have sub : ∀ x, (p.readable x ∧ I x) →
      p.readable x ∧ Among I [(sp + 144, 104), (d, 32)] x := fun x h => ⟨h.1, .inl h.2⟩
  have get (f : Nat × Nat × Word) (mem : f ∈ checking start c d) := holds f mem
  have shift (a b : Nat) : sp + word a + word b = sp + word (a + b) := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  have at_ (a b : Nat) (f : Nat × Nat × Word) (mem : f ∈ checking start c d) (eq : a + b = f.1) :
      readLE m (sp + word a + word b) f.2.1 = f.2.2 := by
    rw [shift, eq]
    exact get f mem
  have align := frame.aligned
  have high := (frame.held.base frame.held.write).1
  have room : Span p.readable (sp + 144) 104 := frame.held.high frame.held.read
    (off := 144) (n := 104) (by change 144 + 104 ≤ 264; decide)
  refine {
    aligned := ?_
    span := Among.span (r := (sp + 144, 104)) room (.head _)
    kind := byte_of_read (b := 1) (get (144, 1, 1) (by field_mem))
    key := ?_
    sig := ?_
    hash := ?_ }
  · dsimp only at align
    rw [BitVec.toNat_add]
    change (sp.toNat + 144) % 2 ^ 64 % 8 = 0
    omega
  · rw [show sp + 144 + 8 = sp + word 152 from shift 144 8]
    exact record.key.copy same sub (get (152, 8, _) (by field_mem))
      (at_ 152 8 (160, 8, _) (by field_mem) rfl) (at_ 152 16 (168, 8, _) (by field_mem) rfl)
  · rw [show sp + 144 + 32 = sp + word 176 from shift 144 32]
    refine record.sig.copy same sub (get (176, 8, _) (by field_mem))
      ((at_ 176 8 (184, 8, _) (by field_mem) rfl).trans ?_)
      ((at_ 176 16 (192, 8, _) (by field_mem) rfl).trans ?_) <;> rw [BitVec.add_assoc] <;> rfl
  rw [show sp + 144 + 80 = sp + word 224 from shift 144 80]
  have ptr : readLE m (sp + word 224) 8 = d := get (224, 8, _) (by field_mem)
  have len : readLE m (sp + word 224 + 8) 8 = 32 := at_ 224 8 (232, 8, _) (by field_mem) rfl
  have cap : readLE m (sp + word 224 + 16) 8 = 32 := at_ 224 16 (240, 8, _) (by field_mem) rfl
  refine ⟨by rw [len, size]; rfl, by rw [cap, size]; decide, ?_, ?_⟩
  · rw [ptr, size]
    exact Among.span (r := (d, 32)) own (.tail _ (.head _))
  rw [ptr, size]
  exact bytes

/-- The conclusion for the frame of the method. -/
def Finishes (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (cost : Nat) (answer : Bool) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + 248 ∧ t.regs 27 = g ∧
    t.regs 10 &&& 0xff = (if answer then 1 else 0) ∧
    GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea [] cost t.mem

/-- After the signature hash the method checks the signature. -/
private theorem checkHash (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (method + 200) (kept link c) cost s)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex)
    (a : s.regs 10 = d ∧ s.regs 11 = 32 ∧ s.regs 12 = 32 ∧ s.regs 13 = 0)
    (own : GoOwned p H ⟨sp, depth, 264⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : e + 104 ≤ depth) (even : link &&& ~~~1 = link)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start (cost + fee)
      (Secp256k1.Schnorr.verify key hash sig)) s := by
  have code := tools.texts (method, btcdRV64TaprootSigVerifierVerify) (by simp)
  have now : InMethod p H sp g depth I start s.mem (method + 200) (kept link c) 0 s :=
    ⟨h.pc, h.stack, h.thread, h.locals.frame, .refl, h.locals.holds, h.locals.inside,
      h.locals.cached⟩
  refine .block (methodRecord now code a record) fun t ⟨ht, t1, t10, t11⟩ => ?_
  have frame := ht.locals.frame
  have effect := ht.locals.effect
  have own' := own.after effect.grown
  have bytes' : ShaReply.argument t.mem d 32 = hash :=
    (effect.argument (len := 32) own.safe (own.parts (rs := methodArea) h.locals.frame
      (of_decide_eq_true rfl))).trans bytes
  have fields := checking_record frame (fun f mem => ht.locals.holds f (List.mem_append_left _ mem))
    record own'.read bytes' size
  have inner : GoFrame p H ⟨sp, depth, 0⟩ g (Among I [(sp + 144, 104), (d, 32)]) t.mem t.mem := by
    refine (frame.enter (d := depth) (top := 0) (Nat.le_refl _) (Nat.zero_le _)).sources
      fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact Source.slot frame (Nat.le_refl _) (Nat.zero_le 144) (by decide : 144 + 104 ≤ 264)
    exact (Source.owned own').enter frame (Nat.le_refl _) (Nat.zero_le _)
  have wide {x : Word × Array (BitVec 8)} (h : Linked p I start x) :
      Linked p (Among I [(sp + 144, 104), (d, 32)]) t.mem x := h.widen frame
  have keyPtr : readLE t.mem (sp + 144 + 8) 8 = readLE start c 8 := by
    rw [BitVec.add_assoc]
    exact ht.locals.holds (152, 8, _) (by field_mem)
  refine .bind (checkRun (D := depth) (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) (wide (tools.texts _ (by simp))) tools.schnorr
    (by rw [ht.stack, ht.thread]; exact inner) ht.locals.cached deep ht.pc
    (by rw [t1]; decide) t10 (by rw [t11]; exact fields) short size
    (by rw [t11, keyPtr]; exact record.full)
    (by have := h.locals.effect.grown.room; have := effect.grown.room; omega))
    fun u ⟨ret, bit, more⟩ => ?_
  rw [ht.stack] at more
  have mid : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea [] (cost + 0)
      t.mem := ⟨frame, h.locals.effect.trans effect, List.forall_mem_nil _,
    List.forall_mem_nil _, ht.locals.cached⟩
  have all := mid.step (os := []) (rs := []) more (fun _ no => by cases no)
    (List.forall_mem_nil _) (List.forall_mem_nil _) (List.forall_mem_nil _)
  have ends : InMethod p H sp g depth I start t.mem (method + 352) (kept link c) (0 + fee) u :=
    ⟨ret.1.trans t1, ret.2.1.trans ht.stack, ret.2.2.trans ht.thread, by
      have base : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start t.mem methodArea
          (kept link c) 0 t.mem :=
        ⟨frame, .refl, fun f mem => ht.locals.holds f (List.mem_append_right _ mem),
          fun f mem => ht.locals.inside f (List.mem_append_right _ mem), ht.locals.cached⟩
      exact base.step (os := []) (rs := []) more (fun _ no => by cases no)
        (of_decide_eq_true rfl) (List.forall_mem_nil _) (List.forall_mem_nil _)⟩
  refine RV64.Served.block (methodLeave ends code (by field_mem) even)
    fun w ⟨wpc, w2, w27, w10, wm⟩ => .done ⟨wpc, w2, w27, by rw [w10, bit], ?_⟩
  rw [wm]
  exact all.weaken (by omega)

/-- A new object lies outside a larger part of the frame. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.taller {J : Word → Prop} {m heap : Memory} {top n : Nat}
    {a : StackArea} {o : Word} (own : GoOwned p H ⟨a.sp, a.depth, top⟩ J o n heap)
    (f : GoFrame p H a g I start m) (free : ∀ j, j < n → ¬H.live m (o + word j))
    (sub : ∀ x, I x → J x) : GoOwned p H a I o n heap :=
  { own with
    off := ⟨own.off.1, fun j hj => f.used.free_off f.held (free j hj)⟩
    apart := fun x mem => own.apart x (sub x mem) }

/-- The method computes the signature hash and returns the verdict. -/
private theorem hashed (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start here (kept link c) cost s)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (own : ∀ r ∈ os, Source p H ⟨sp, depth, 88⟩ s.mem r.1 r.2)
    (offers : Offers p lib H low price (Among I os) s.mem list cs)
    (choice : (picked cs).1 = annex ∧ (picked cs).2 = none)
    (passes : Passes v list (word cs.length) s.regs) (ret : s.regs 1 = method + 200)
    (deep : e + 256 ≤ depth ∧ low + 192 ≤ depth) (even : link &&& ~~~1 = link)
    (short : key.length ≤ most ∧ sig.length ≤ most)
    (room : cost + totalCost H fee price cs + fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start (cost + totalCost H fee price cs + fee)
      (verdict outs tx i kind annex key sig)) s := by
  have frame := h.locals.frame
  have inner := (frame.enter (d := depth) (top := 88) (Nat.le_refl _)
    (by change 88 ≤ 264; decide)).sources own
  have same : tx.body = TxRead.body s.mem v.tx :=
    body_.trans (given.tx.body fun x mem => frame.same x mem.2).symm
  have code := tools.texts (method, btcdRV64TaprootSigVerifierVerify) (by simp)
  refine .bind (run (tools.hash.widen frame) (given.kept frame.same fun _ => .inl) same offers
    passes h.pc h.stack (by rw [h.thread]; exact inner) h.locals.cached deep (by rw [ret]; decide)
    (by have := h.locals.effect.grown.room; omega)) fun t ⟨back, answer, effect⟩ => ?_
  have locals := h.locals.step (os := []) (rs := [(8, 80)]) effect (fun _ no => by cases no)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have ht : InMethod p H sp g depth I start start (method + 200) (kept link c)
      (cost + totalCost H fee price cs) t :=
    ⟨back.1.trans ret, back.2.1.trans h.stack, back.2.2.trans h.thread, locals⟩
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
    intro ⟨d, t10, t11, t12, t13, _, mine, free, bytes⟩
    exact checkHash tools ht record ⟨t10, t11, t12, t13⟩
      (mine.taller frame free fun _ => .inl) bytes hash.2 (by omega) even short room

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
  have cell : Span p.readable (sp + 112) 8 := frame.held.high frame.held.read
    (off := 112) (n := 8) (by change 112 + 8 ≤ 264; decide)
  have base := frame.aligned
  have wide {x : Word × Array (BitVec 8)} (h : Linked p I start x) :
      Linked p (Among I [(sp + 112, 8), (o, 32)]) m x := h.widen frame
  have first : readLE m o 8 = btcdRV64KeyPathWithAnnexBase := by
    have := holds (0, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
    rwa [show o + word 0 = o from BitVec.add_zero _] at this
  have small : (word annex.length).toNat = annex.length :=
    Nat.mod_eq_of_lt (by have := slice.room; have := (readLE start (ptr + 16) 8).isLt; omega)
  have second : readLE m (o + 8) 8 = readLE start ptr 8 := holds (8, 8, _) (.head _)
  have third : readLE m (o + 24) 8 = cap := holds (24, 8, _) (.tail _ (.head _))
  have fourth : readLE m (o + 16) 8 = len := holds (16, 8, _) (.tail _ (.tail _ (.head _)))
  have option := annexOption (script := false) (wide (tools.texts _ (by simp)))
    (fun t mem => wide (tools.hash.texts t mem)) (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) (tools.table.widen frame)
    ((tools.hash.types .buffer).widen frame) tools.hash.makes tools.annex deep
    align (Among.span (r := (o, 32)) own.read (.tail _ (.head _))) first second
    (fourth.trans (size.trans slice.size)) (by rw [third, room]; exact slice.room)
    (slice.span.mono fun _ h => ⟨h.1, .inl h.2⟩)
    ((frame.argument (by rw [small]; exact slice.span.mono fun _ h => h.2)).trans slice.bytes) long
    ⟨tools.quiet.1.mono fun _ h => ⟨h.1, .inl h.2⟩,
      (frame.read (tools.quiet.1.mono fun _ h => h.2)).trans tools.quiet.2⟩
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
      exact option }

/-- With an annex the method makes the option and computes the hash with it. -/
private theorem withAnnex {annex : List UInt8}
    (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (method + 54) (kept link c) 0 s)
    (at_ : s.regs 5 = readLE start (c + 112) 8) (arg : s.regs 10 = c)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig (some annex))
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (long : (Script.Sighash.serializeScriptCode annex).length ≤ most)
    (small : 8 ≤ e) (deep : e + 280 ≤ depth) (even : link &&& ~~~1 = link)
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
    passes u1 (by omega) even short (by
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
    (record : VerifierAt (fun x => p.readable x ∧ I x) s.mem (s.regs 10) v key sig annex)
    (given : Given p I s.mem v kind i outs most) (body_ : tx.body = TxRead.body s.mem v.tx)
    (long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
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
        ⟨rfl, rfl⟩ passes u1 (by omega) even short (by
          simp only [annexChoice] at room; omega))
        fun w ⟨a, b, c, d, locals⟩ => ⟨a, b, c, d, locals.weaken (by
          simp only [annexChoice]; omega)⟩
    | some annex =>
      have some := record.annex annex rfl
      rw [ite_eq_right some.1] at ht
      refine withAnnex tools ht t5 t10 record given body_ (long annex rfl) deep.1 (by omega) even
        short ?_
      simpa only [annexChoice] using room
  · rw [t2]
    exact BitVec.sub_add_cancel _ _
  exact (GoLocals.higher (k := 248) (a := ⟨s.regs 2, D, 16⟩) (area := [(8, 8)]) (l := []) locals
    frame (by dsimp only; omega)).effect

end BtcLean.Impl.ISA.RV64.Taproot
