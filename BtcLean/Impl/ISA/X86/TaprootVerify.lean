import BtcLean.Impl.ISA.X86.SchnorrCheck
import BtcLean.Impl.ISA.X86.TaprootHash
import BtcLean.Impl.ISA.X86.TaprootVerifyCheck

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

/-- The code, the constants and the services of the method. -/
structure VerifierTools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (I : Word → Prop) (start : Memory) (e fee most : Nat) : Prop where
  /-- The signature hash. -/
  hash : Tools p lib H depth I start e fee most
  /-- The method, the closure for the annex, and the functions that they
  call. -/
  texts : ∀ t ∈ [(method, btcdAMD64TaprootSigVerifierVerify), annexed false,
    (btcdAMD64WriteVarBytesBase, btcdAMD64WriteVarBytes),
    (btcdAMD64BufferBytesBase, btcdAMD64BufferBytes), (btcdAMD64HashBBase, btcdAMD64HashB),
    (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature),
    (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck),
    (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify)], Linked p I start t
  /-- The method table of a buffer. -/
  table : Constant p I start (btcdAMD64WriterITabBase, btcdAMD64WriterITab)
  /-- The calls of the closure. -/
  annex : AnnexCalls p lib H e most fee
  /-- The calls of the BIP340 package. -/
  schnorr : SchnorrCalls p lib H e most fee
  /-- The write barrier is off. -/
  quiet : Quiet p I start

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link c d list : Word}
  {D depth e fee cost i most low price : Nat} {I : Word → Prop} {start : Memory} {s t : State}
  {v : Args} {kind : UInt8} {outs : List TxOut} {cs : Choices} {tx : Tx} {l : Fields}
  {key sig hash : List UInt8} {annex : Option (List UInt8)} {os : List (Word × Nat)}

/-- The record in the frame of the method describes the Schnorr check. -/
theorem checking_record {m : Memory} (frame : GoFrame p H ⟨sp, depth, 264⟩ g I start m)
    (holds : Holds m sp (checking start c d))
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex)
    (own : Span p.readable d 32) (bytes : ShaReply.argument m d 32 = hash)
    (size : hash.length = 32) :
    SchnorrRecord (fun x => p.readable x ∧ Among I [(sp + 136, 104), (d, 32)] x) m (sp + 136)
      key sig hash := by
  have same : ∀ x, (p.readable x ∧ I x) → m x = start x := fun x h => frame.same x h.2
  have sub : ∀ x, (p.readable x ∧ I x) →
      p.readable x ∧ Among I [(sp + 136, 104), (d, 32)] x := fun x h => ⟨h.1, .inl h.2⟩
  have get (f : Nat × Nat × Word) (mem : f ∈ checking start c d) := holds f mem
  have shift (a b : Nat) : sp + word a + word b = sp + word (a + b) := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  have at_ (a b : Nat) (f : Nat × Nat × Word) (mem : f ∈ checking start c d) (eq : a + b = f.1) :
      readLE m (sp + word a + word b) f.2.1 = f.2.2 := by
    rw [shift, eq]
    exact get f mem
  have align := frame.aligned
  have high := (frame.held.base frame.held.write).1
  have room : Span p.readable (sp + 136) 104 := frame.held.high frame.held.read
    (off := 136) (n := 104) (by change 136 + 104 ≤ 264; decide)
  refine {
    aligned := ?_
    span := Among.span (r := (sp + 136, 104)) room (.head _)
    kind := byte_of_read (b := 1) (get (136, 1, 1) (by field_mem))
    key := ?_
    sig := ?_
    hash := ?_ }
  · dsimp only at align
    rw [BitVec.toNat_add]
    change (sp.toNat + 136) % 2 ^ 64 % 8 = 0
    omega
  · rw [show sp + 136 + 8 = sp + word 144 from shift 136 8]
    exact record.key.copy same sub (get (144, 8, _) (by field_mem))
      (at_ 144 8 (152, 8, _) (by field_mem) rfl) (at_ 144 16 (160, 8, _) (by field_mem) rfl)
  · rw [show sp + 136 + 32 = sp + word 168 from shift 136 32]
    refine record.sig.copy same sub (get (168, 8, _) (by field_mem))
      ((at_ 168 8 (176, 8, _) (by field_mem) rfl).trans ?_)
      ((at_ 168 16 (184, 8, _) (by field_mem) rfl).trans ?_) <;> rw [BitVec.add_assoc] <;> rfl
  rw [show sp + 136 + 80 = sp + word 216 from shift 136 80]
  have ptr : readLE m (sp + word 216) 8 = d := get (216, 8, _) (by field_mem)
  have len : readLE m (sp + word 216 + 8) 8 = 32 := at_ 216 8 (224, 8, _) (by field_mem) rfl
  have cap : readLE m (sp + word 216 + 16) 8 = 32 := at_ 216 16 (232, 8, _) (by field_mem) rfl
  refine ⟨by rw [len, size]; rfl, by rw [cap, size]; decide, ?_, ?_⟩
  · rw [ptr, size]
    exact Among.span (r := (d, 32)) own (.tail _ (.head _))
  rw [ptr, size]
  exact bytes

/-- The conclusion for the frame of the method. -/
def Finishes (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (cost : Nat) (answer : Bool) (t : State) : Prop :=
  Runs link (sp + 256) g t ∧ t.regs 0 &&& 0xff = (if answer then 1 else 0) ∧
    GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea [] cost t.mem

/-- After the signature hash the method checks the signature. -/
private theorem checkHash (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (Runs (method + 261) sp g) (kept link c) cost s)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex)
    (a : s.regs 0 = d ∧ s.regs 3 = 32 ∧ s.regs 1 = 32 ∧ s.regs 7 = 0)
    (own : GoOwned p H ⟨sp, depth, 264⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : e + 128 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start (cost + fee)
      (Secp256k1.Schnorr.verify key hash sig)) s := by
  have user := tools.hash.user
  have code := tools.texts (method, btcdAMD64TaprootSigVerifierVerify) (by simp)
  have now : InMethod p H sp g depth I start s.mem (Runs (method + 261) sp g) (kept link c) 0 s :=
    ⟨h.run, h.locals.frame, .refl, h.locals.holds, h.locals.inside, h.locals.cached⟩
  refine .block (methodRecord user now code (by omega) a record) fun t ⟨ht, t0, t3⟩ => ?_
  have frame := ht.locals.frame
  have effect := ht.locals.effect
  have own' := own.after effect.grown
  have bytes' : ShaReply.argument t.mem d 32 = hash :=
    (effect.argument (len := 32) own.safe (own.parts (rs := methodArea) h.locals.frame
      (of_decide_eq_true rfl))).trans bytes
  have fields := checking_record frame (fun f mem => ht.locals.holds f (List.mem_append_left _ mem))
    record own'.read bytes' size
  have inner : GoFrame p H ⟨sp, depth, 0⟩ g (Among I [(sp + 136, 104), (d, 32)]) t.mem t.mem := by
    refine (frame.enter (d := depth) (top := 0) (Nat.le_refl _) (Nat.zero_le _)).sources
      fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact Source.slot frame (Nat.le_refl _) (Nat.zero_le 136) (by decide : 136 + 104 ≤ 264)
    exact (Source.owned own').enter frame (Nat.le_refl _) (Nat.zero_le _)
  have wide {x : Word × Array (BitVec 8)} (h : Linked p I start x) :
      Linked p (Among I [(sp + 136, 104), (d, 32)]) t.mem x := h.widen frame
  have keyPtr : readLE t.mem (sp + 136 + 8) 8 = readLE start c 8 := by
    rw [BitVec.add_assoc]
    exact ht.locals.holds (144, 8, _) (by field_mem)
  refine .bind (checkRun (D := depth) user (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) (wide (tools.texts _ (by simp))) tools.schnorr
    inner ht.locals.cached deep ht.run t0 (by rw [t3]; exact fields) short size
    (by rw [t3, keyPtr]; exact record.full)
    (by have := h.locals.effect.grown.room; have := effect.grown.room; omega))
    fun u ⟨ret, bit, more⟩ => ?_
  have mid : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea [] (cost + 0)
      t.mem := ⟨frame, h.locals.effect.trans effect, List.forall_mem_nil _,
    List.forall_mem_nil _, ht.locals.cached⟩
  have all := mid.step (os := []) (rs := []) more (fun _ no => by cases no)
    (List.forall_mem_nil _) (List.forall_mem_nil _) (List.forall_mem_nil _)
  have ends : InMethod p H sp g depth I start t.mem (Runs (method + 479) sp g) (kept link c)
      (0 + fee) u :=
    ⟨ret, by
      have base : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start t.mem methodArea
          (kept link c) 0 t.mem :=
        ⟨frame, .refl, fun f mem => ht.locals.holds f (List.mem_append_right _ mem),
          fun f mem => ht.locals.inside f (List.mem_append_right _ mem), ht.locals.cached⟩
      exact base.step (os := []) (rs := []) more (fun _ no => by cases no)
        (of_decide_eq_true rfl) (List.forall_mem_nil _) (List.forall_mem_nil _)⟩
  refine Served.block (methodLeave user ends code (by field_mem) canonical)
    fun w ⟨wr, w0, wm⟩ => .done ⟨wr, by rw [w0, bit], ?_⟩
  rw [wm]
  exact all.weaken (by omega)

/-- The method computes the signature hash and returns the verdict. -/
private theorem hashed (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (Calls here (method + 261) sp g)
      (passing list (word cs.length) link c) cost s)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (own : ∀ r ∈ os, Source p H ⟨s.regs 4, depth - 8, 88⟩ s.mem r.1 r.2)
    (offers : Offers p lib H low price (Among I os) s.mem list cs)
    (choice : (picked cs).1 = annex ∧ (picked cs).2 = none) (passes : Passes v s.regs)
    (deep : e + 272 ≤ depth ∧ low + 200 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (short : key.length ≤ most ∧ sig.length ≤ most)
    (room : cost + totalCost H fee price cs + fee ≤ H.room start) :
    Served p lib (Finishes p H sp g link depth I start (cost + totalCost H fee price cs + fee)
      (verdict outs tx i kind annex key sig)) s := by
  have user := tools.hash.user
  have frame := h.locals.frame
  have entry := (h.run.enter (d := depth - 8) (slots := 88) frame (tools.hash.texts _ (.head _))
    (by omega) (by decide)).frame.sources own
  have same : tx.body = TxRead.body s.mem v.tx :=
    body_.trans (given.tx.body fun x mem => frame.same x mem.2).symm
  have code := tools.texts (method, btcdAMD64TaprootSigVerifierVerify) (by simp)
  have at_ : s.regs 4 = sp - 8 := h.run.run.stack
  have stack : Holds s.mem (sp - 8) (onStack (method + 261) list (word cs.length)) := by
    intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    have zero := h.know (0, 8, list) (by field_mem)
    have eight := h.know (8, 8, word cs.length) (by field_mem)
    dsimp only at zero eight
    rcases mem with rfl | rfl | rfl <;> dsimp only
    · rw [show sp - 8 + word 0 = sp - 8 from BitVec.add_zero _]
      exact h.run.link
    · rw [show sp - 8 + word 8 = sp + word 0 by simp only [word]; bv_decide]
      exact zero
    rw [show sp - 8 + word 16 = sp + word 8 by simp only [word]; bv_decide]
    exact eight
  rw [at_, h.run.run.thread] at entry
  have less : depth - 192 = depth - 8 - 184 := by omega
  refine .bind (run (S := sp - 8) (D := depth - 8) (less ▸ tools.hash.widen frame)
    (given.kept frame.same fun _ => .inl) same offers
    passes h.run.run stack entry h.locals.cached (by omega) (by decide)
    (by have := h.locals.effect.grown.room; omega)) fun t ⟨back, answer, effect⟩ => ?_
  have total : GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, 264⟩ [(24, 56)])
      (totalCost H fee price cs) s.mem t.mem := by
    refine frame.lift (k := 8) (by dsimp only; omega) effect fun r mem => .inr ?_
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨_, .head _, ?_⟩
    rw [show sp - 8 + 32 = sp + word 24 by simp only [word]; bv_decide]
    exact .refl _
  have base := h.locals.forget (l' := kept link c) fun _ mem => .tail _ (.tail _ mem)
  have locals := base.step (os := []) (rs := [(24, 56)]) total (fun _ no => by cases no)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  rw [BitVec.sub_add_cancel] at back
  have ht : InMethod p H sp g depth I start start (Runs (method + 261) sp g) (kept link c)
      (cost + totalCost H fee price cs) t := ⟨back, locals⟩
  rw [choice.1, choice.2] at answer
  unfold verdict
  revert answer
  cases Script.Sighash.taproot outs tx i kind annex none with
  | none =>
    intro ⟨_, _, _, t7⟩
    refine Served.block (methodFail user ht code t7 (by field_mem) canonical)
      fun w ⟨wr, w0, wm⟩ => .done ⟨wr, by rw [w0]; rfl, ?_⟩
    rw [wm]
    exact (ht.locals.forget fun _ no => by cases no).weaken (by omega)
  | some hash =>
    intro ⟨d, t0, t3, t1, t7, _, mine, free, bytes⟩
    have deeper := frame.deeper (k := 8) (by dsimp only; omega) rfl
    have mine : GoOwned p H (StackArea.deeper ⟨sp, depth, 264⟩ 8) I d 32 t.mem :=
      GoOwned.taller (a := StackArea.deeper ⟨sp, depth, 264⟩ 8) (top := 88) mine deeper free
        fun _ => .inl
    exact checkHash tools ht record ⟨t0, t3, t1, t7⟩
      (mine.higher (k := 8) frame (by dsimp only; omega)) bytes hash.2 (by omega) canonical short
      room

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
      (sp + 104) [(o, fun x => (some annex, x.2))] := by
  have cell : Span p.readable (sp + 104) 8 := frame.held.high frame.held.read
    (off := 104) (n := 8) (by change 104 + 8 ≤ 264; decide)
  have wide {x : Word × Array (BitVec 8)} (h : Linked p I start x) :
      Linked p (Among I [(sp + 104, 8), (o, 32)]) m x := h.widen frame
  have first : readLE m o 8 = btcdAMD64KeyPathWithAnnexBase := by
    have := holds (0, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
    rwa [show o + word 0 = o from BitVec.add_zero _] at this
  have small : (word annex.length).toNat = annex.length :=
    Nat.mod_eq_of_lt (by have := slice.room; have := (readLE start (ptr + 16) 8).isLt; omega)
  have second : readLE m (o + 8) 8 = readLE start ptr 8 := holds (8, 8, _) (.head _)
  have third : readLE m (o + 24) 8 = cap := holds (24, 8, _) (.tail _ (.head _))
  have fourth : readLE m (o + 16) 8 = len := holds (16, 8, _) (.tail _ (.tail _ (.head _)))
  have option := annexOption (script := false) tools.hash.user (wide (tools.texts _ (by simp)))
    (fun t mem => wide (tools.hash.texts t mem)) (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) (wide (tools.texts _ (by simp))) (tools.table.widenX86 frame)
    ((tools.hash.types .buffer).widenX86 frame) tools.hash.makes tools.annex deep
    (Among.span (r := (o, 32)) own.read (.tail _ (.head _))) first second
    (fourth.trans (size.trans slice.size)) (by rw [third, room]; exact slice.room)
    (slice.span.mono fun _ h => ⟨h.1, .inl h.2⟩)
    ((frame.argument (by rw [small]; exact slice.span.mono fun _ h => h.2)).trans slice.bytes) long
    ⟨tools.quiet.1.mono fun _ h => ⟨h.1, .inl h.2⟩,
      (frame.read (tools.quiet.1.mono fun _ h => h.2)).trans tools.quiet.2⟩
  exact {
    table := Among.span (r := (sp + 104, 8)) cell (.head _)
    entry := fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      rw [show sp + 104 + word (8 * 0) = sp + 104 from BitVec.add_zero _]
      exact slot (104, 8, o) one
    serves := fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact option }

/-- With an annex the method makes the option and computes the hash with it. -/
private theorem withAnnex {annex : List UInt8}
    (tools : VerifierTools p lib H (depth - 192) I start e fee most)
    (h : InMethod p H sp g depth I start start (Runs (method + 54) sp g) (kept link c) 0 s)
    (at_ : s.regs 2 = readLE start (c + 112) 8) (arg : s.regs 0 = c)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig (some annex))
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
  refine (hashed (low := e + 96) (cs := [(o, fun x => (some annex, x.2))]) tools base record given
    body_ (fun r mem => ?_) offers ⟨rfl, rfl⟩ passes (by omega) canonical short (by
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
    (record : VerifierAt (fun x => p.readable x ∧ I x) s.mem (s.regs 0) v key sig annex)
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
        hu record given body_ (fun _ no => by cases no)
        ⟨⟨by decide, fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
          fun j hj => absurd hj (Nat.not_lt_zero _), fun _ no => by cases no⟩
        ⟨rfl, rfl⟩ passes (by omega) call.canonical short (by
          simp only [annexChoice] at room; omega))
        fun w ⟨a, b, locals⟩ => ⟨a, b, locals.weaken (by simp only [annexChoice]; omega)⟩
    | some annex =>
      have some := record.annex annex rfl
      rw [ite_eq_right some.1] at ht
      refine withAnnex tools ht t2 t0 record given body_ (long annex rfl) deep.1 (by omega)
        call.canonical short ?_
      simpa only [annexChoice] using room
  · rwa [show S - word 256 + 256 = S from BitVec.sub_add_cancel _ _] at tr
  have done : GoEffect p writerAssert H S (GoLocals.parts ⟨S, D, 8⟩ [(0, 8)]) _ s.mem t.mem :=
    (closed (k := 256) (T := 8) (area := [(0, 8)]) locals frame (by omega)).effect
  rwa [show GoLocals.parts ⟨S, D, 8⟩ [(0, 8)] = [(S, 8)] from
    congrArg (fun a => [(a, 8)]) (BitVec.add_zero S)] at done

end BtcLean.Impl.ISA.X86.Taproot
