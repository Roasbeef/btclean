import BtcLean.Impl.ISA.RV64.SigCacheChecks
import BtcLean.Impl.ISA.RV64.WitnessMethod

/-!
  # The segwit method Verify in btcd on RV64

  Checked claims:
  * The method returns the ECDSA verdict over the BIP143 signature hash.
  * Of the bytes that the caller uses it changes only the saved receiver.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn put)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- What the method may take from the heap. -/
def segwitCost (H : GoHeap) (V : Service) (fee : Nat) : Nat :=
  H.charge 32 + SegwitHash.hashing H fee + V.fee

/-- The method returned with a verdict. It may have changed the slot in which
it saved its receiver. -/
structure Verified (H : GoHeap) (fee : Nat) (bit : Bool) (s t : State) : Prop where
  /-- Control is back at the caller. -/
  back : Back s t
  /-- The result. -/
  bit : t.regs 10 &&& 0xff = if bit then 1 else 0
  /-- The call may take from the heap. -/
  grown : H.Grown fee s.mem t.mem
  /-- The other bytes in use keep their values. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → 8 ≤ (x - (s.regs 2 + 8)).toNat → t.mem x = s.mem x

/-- The linked code of the method and its callees. -/
def segwitTexts : List (Word × Array (BitVec 8)) :=
  [(segwitMethod, btcdRV64VerifySegwitV0),
    (btcdRV64CheckSignatureBase, btcdRV64CheckSignature),
    (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck),
    (SegwitHash.here, btcdRV64WitnessSignatureHash)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {sp g c vm link d : Word}
  {D depth e fee i cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {v : Segwit.Args} {key der raw hash : List UInt8} {l : Fields}

/-- The frame holds the record of the check, which names its signature again as the
one for the cache. -/
theorem recordAt (run : InSegwit p H sp g depth I start first btcdRV64CheckSignatureBase
      (checked start c d ++ segwitSaved link c) cost s)
    (object : WitnessObject (fun x => p.readable x ∧ I x) start c vm v key der)
    (read : Span p.readable d 32) (small : hash.length = 32)
    (bytes : ShaReply.argument s.mem d 32 = hash) :
    EcdsaRecord (fun x => p.readable x ∧ ((I x ∨ Near (sp + word 72) 104 x) ∨ Near d 32 x))
        s.mem (sp + 72) key der hash ∧
      SliceAt (fun x => p.readable x ∧ ((I x ∨ Near (sp + word 72) 104 x) ∨ Near d 32 x))
        s.mem (sp + 72 + 56) der := by
  have both {P Q : Word → Prop} {b : Word} {n : Nat} (h : Span P b n) (k : Span Q b n) :
      Span (fun x => P x ∧ Q x) b n := ⟨h.1, fun i hi => ⟨h.2 i hi, k.2 i hi⟩⟩
  have frame := run.locals.frame
  have align := frame.aligned
  have whole := (frame.held.base frame.held.write).1
  dsimp only at align whole
  have at_ (off : Nat) (w : Word) (mem : (72 + off, 8, w) ∈ checked start c d) :
      readLE s.mem (sp + 72 + word off) 8 = w := by
    rw [BitVec.add_assoc, show (72 : Word) + word off = word (72 + off) from
      (BitVec.ofNat_add 72 off).symm]
    exact run.locals.holds (72 + off, 8, w) (List.mem_append_left _ mem)
  have input {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      Span (fun x => p.readable x ∧ ((I x ∨ Near (sp + word 72) 104 x) ∨ Near d 32 x)) b n :=
    span.mono fun _ h => ⟨h.1, .inl (.inl h.2)⟩
  have split (x : Word) (a b : Nat) : x + word a + word b = x + word (a + b) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have slice {n off : Nat} {bs : List UInt8}
      (at0 : readLE s.mem (sp + 72 + word off) 8 = readLE start (c + word n) 8)
      (at8 : readLE s.mem (sp + 72 + word (off + 8)) 8 = readLE start (c + word (n + 8)) 8)
      (at16 : readLE s.mem (sp + 72 + word (off + 16)) 8 = readLE start (c + word (n + 16)) 8)
      (old : SliceAt (fun x => p.readable x ∧ I x) start (c + word n) bs) :
      SliceAt (fun x => p.readable x ∧ ((I x ∨ Near (sp + word 72) 104 x) ∨ Near d 32 x)) s.mem
        (sp + 72 + word off) bs := by
    rw [← split, ← split] at at8 at16
    have len : (word bs.length).toNat = bs.length := by
      have := old.room
      have := (readLE start (c + word n + 16) 8).isLt
      exact Nat.mod_eq_of_lt (by omega)
    exact {
      size := at8.trans old.size
      room := by
        rw [show readLE s.mem (sp + 72 + word off + 16) 8 = _ from at16]
        exact old.room
      span := by rw [at0]; exact input old.span
      bytes := by
        rw [at0]
        exact (frame.argument (by rw [len]; exact old.span.mono fun _ h => h.2)).trans old.bytes }
  have first := at_ 0 0 (by field_mem)
  rw [show sp + 72 + word 0 = sp + 72 from BitVec.add_zero _] at first
  refine ⟨?_, slice (off := 56) (n := 32) (at_ 56 _ (by field_mem)) (at_ 64 _ (by field_mem))
    (at_ 72 _ (by field_mem)) object.der⟩
  exact {
    aligned := by
      change (sp + word 72).toNat % 8 = 0
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    span := both (frame.held.high frame.held.read (off := 72) (n := 104) (by decide : _ ≤ 192))
      ((Near.span (frame.held.high frame.held.read (off := 72) (n := 104)
        (by decide : _ ≤ 192))).mono fun _ h => .inl (.inr h))
    kind := by
      have := congrArg (BitVec.truncate 8) first
      simpa [readLE] using this
    key := slice (off := 8) (n := 56) (at_ 8 _ (by field_mem)) (at_ 16 _ (by field_mem))
      (at_ 24 _ (by field_mem)) object.key
    der := slice (off := 32) (n := 32) (at_ 32 _ (by field_mem)) (at_ 40 _ (by field_mem))
      (at_ 48 _ (by field_mem)) object.der
    hash := {
      size := (congrArg (readLE s.mem · 8) (split _ 80 8)).trans
        ((at_ 88 _ (by field_mem)).trans (by rw [small]; rfl))
      room := by
        rw [show readLE s.mem (sp + 72 + 80 + 16) 8 = 32 from
          (congrArg (readLE s.mem · 8) (split _ 80 16)).trans (at_ 96 _ (by field_mem)), small]
        decide
      span := by
        rw [show readLE s.mem (sp + 72 + 80) 8 = d from at_ 80 _ (by field_mem), small]
        exact both read ((Near.span read).mono fun _ h => .inr h)
      bytes := by
        rw [show readLE s.mem (sp + 72 + 80) 8 = d from at_ 80 _ (by field_mem), small]
        exact bytes }
    caps := by
      refine ⟨?_, ?_, ?_⟩
      · exact (congrArg BitVec.toNat (at_ 24 _ (by field_mem))).trans_lt object.caps.2
      · exact (congrArg BitVec.toNat (at_ 48 _ (by field_mem))).trans_lt object.caps.1
      exact (congrArg BitVec.toNat (at_ 96 _ (by field_mem))).trans_lt (by decide) }

/-- From the return of the signature hash to the return of checkSignature. -/
theorem segwitCheck (texts : ∀ t ∈ segwitTexts, Linked p I start t)
    (checks : SigCache.Checks p lib H V) (given : EcdsaCode p I V start)
    (cache : SigCache.Allowed p V.allows I start (readLE start (vm + 88) 8))
    (run : InSegwit p H sp g depth I start s.mem (segwitMethod + 106) (segwitSaved link c) 0 s)
    (a : s.regs 10 = d ∧ s.regs 11 = 32 ∧ s.regs 12 = 32 ∧ s.regs 13 = 0)
    (own : GoOwned p H ⟨sp, depth, 192⟩ I d 32 s.mem)
    (object : WitnessObject (fun x => p.readable x ∧ I x) start c vm v key der)
    (deep : V.depth + 104 ≤ depth) (parsed : key.length ≠ 32)
    (short : key.length ≤ 520 ∧ der.length < 520)
    (small : hash.length = 32) (bytes : ShaReply.argument s.mem d 32 = hash)
    (room : V.fee ≤ H.room s.mem) :
    Served p lib (fun w => ∃ u, InSegwit p H sp g depth I start s.mem btcdRV64CheckSignatureBase
        (checked start c d ++ segwitSaved link c) 0 u ∧ u.regs 1 = segwitMethod + 254 ∧
      Replied H V.fee (Secp256k1.Ecdsa.verifyEncoded false key der hash) u w) s := by
  refine .block (segwitRecord run (texts _ (.head _)) a object) fun u ⟨hu, u1, u10, u11⟩ => ?_
  have frame := hu.locals.frame
  have grown := hu.locals.effect.grown
  have mine := own.after grown
  have bytes' : ShaReply.argument u.mem d 32 = hash := by
    refine Eq.trans ?_ bytes
    unfold ShaReply.argument
    congr 1
    funext j
    refine congrArg UInt8.ofBitVec (hu.locals.effect.kept _ (own.safe.2 j j.isLt) fun r mem => ?_)
    have off := own.off.2 j j.isLt
    simp only [segwitArea, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact run.locals.frame.held.off_high (off := 0) (n := 176) off (by decide : _ ≤ 192)
    exact run.locals.frame.held.off_high (off := 184) (n := 8) off (by decide : _ ≤ 192)
  have base : sp - word 0 = sp := BitVec.sub_zero _
  have nest := frame.nest (k := 0) (d := depth) (top := 0) 72 104 (by dsimp only; omega)
    (by omega) (by decide : _ ≤ 192) rfl
  have near {x : Word} (inside : Near d 32 x) : ∃ j < 32, x = d + word j :=
    ⟨(x - d).toNat, inside, by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have all := nest.protect (J := Near d 32) (fun x inside => by
      obtain ⟨j, lt, rfl⟩ := near inside
      exact frame.held.off_callee (k := 0) (d := depth) (n := 0) (mine.off.2 j lt)
        (by dsimp only; omega) (by omega)) (fun x inside => by
      obtain ⟨j, lt, rfl⟩ := near inside
      exact frame.held.safe (k := 0) (mine.safe.2 j lt) (by omega))
  dsimp only at all
  rw [base] at all
  have sub : ∀ x, I x → (I x ∨ Near (sp + word 72) 104 x) ∨ Near d 32 x := fun _ h => .inl (.inl h)
  have ⟨record, again⟩ := recordAt hu object own.read small bytes'
  refine (checks (fun x => (I x ∨ Near (sp + word 72) 104 x) ∨ Near d 32 x) u key der hash depth
    (linkedMore (texts _ (.tail _ (.head _))) sub frame.same)
    (linkedMore (texts _ (.tail _ (.tail _ (.head _)))) sub frame.same)
    (given.now sub frame.same) (by rw [hu.stack, hu.thread]; exact all) deep hu.pc
    (by rw [u1]; decide) (by rw [u10]; exact cache.now sub frame.same) (by rw [u11]; exact record)
    (by rw [u11]; exact again) parsed short small
    (by have := grown.room; omega)).bind fun w reply => .done ⟨u, hu, u1, reply⟩

/-- With any signature cache that the check allows, the method returns the ECDSA
verdict over the BIP143 signature hash. -/
theorem segwitRun (env : Segwit.Env p lib H (D - 176 - 432) I s.mem e fee v raw i)
    (hashed : Segwit.Hashed s.mem v) (texts : ∀ t ∈ segwitTexts, Linked p I s.mem t)
    (checks : SigCache.Checks p lib H V) (given : EcdsaCode p I V s.mem)
    (cache : SigCache.Allowed p V.allows I s.mem (readLE s.mem (vm + 88) 8))
    (frame : GoFrame p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 608 ≤ D ∧ V.depth + 280 ≤ D)
    (pc : s.pc = segwitMethod) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (object : WitnessObject (fun x => p.readable x ∧ I x) s.mem (s.regs 10) vm v key der)
    (parsed : key.length ≠ 32) (short : key.length ≤ 520 ∧ der.length < 520)
    (room : segwitCost H V fee ≤ H.room s.mem) :
    Served p lib (Verified H (segwitCost H V fee)
      (Secp256k1.Ecdsa.verifyEncoded false key der (SegwitHash.digest s.mem v raw i)) s) s := by
  unfold segwitCost at room ⊢
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem [(8, 8)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (segwitEnter (texts _ (.head _)) base (by omega) pc rfl rfl rfl rfl object)
    fun t ⟨ht, t1, passes⟩ => ?_
  have inner : GoFrame p H ⟨t.regs 2, D - 176, 72⟩ (t.regs 27) I s.mem t.mem := by
    rw [ht.stack, ht.thread]
    exact ht.locals.frame.enter (d := D - 176) (top := 72) (Nat.le_refl _) (by decide : _ ≤ 192)
  have left := ht.locals.effect.grown.room
  refine (SegwitHash.run (depth := D - 176) env hashed
    (texts _ (.tail _ (.tail _ (.tail _ (.head _))))) (by omega) inner ht.pc (by rw [t1]; decide)
    passes ht.locals.cached (by omega)).bind
    fun u ⟨back, o, u10, u11, u12, u13, u14, own, free, bytes, effect⟩ => ?_
  rw [ht.stack] at effect own
  have hu := ht.locals.step (os := []) (rs := [(8, 64)]) effect (fun _ no => by cases no)
    (of_decide_eq_true rfl) (by decide)
    (by change ∀ r ∈ [(8, 64)], r.1 + r.2 ≤ 192; decide)
  have at_ : InSegwit p H (s.regs 2 - word 176) (s.regs 27) (D - 176) I s.mem s.mem
      (segwitMethod + 106) (segwitSaved (s.regs 1) (s.regs 10)) _ u :=
    ⟨back.1.trans t1, back.2.1.trans ht.stack, back.2.2.trans ht.thread, hu⟩
  have mine : GoOwned p H ⟨s.regs 2 - word 176, D - 176, 192⟩ I o 32 u.mem :=
    .fresh ht.locals.frame own.read own.write free fun j hj => (own.safe.2 j hj).live
  have small : (SegwitHash.digest s.mem v raw i).length = 32 := by
    rw [← bytes, ShaReply.argument, List.length_ofFn]
    rfl
  refine (segwitCheck texts checks given cache { at_ with locals := { hu with effect := .refl } }
    ⟨u10, u11, u12, u13⟩ mine object (by omega) parsed short small bytes (by
      have := hu.effect.grown.room; omega)).bind fun w ⟨x, hx, x1, reply⟩ => ?_
  have whole : GoFrame p H ⟨x.regs 2, D - 176, 192⟩ (s.regs 27) I s.mem x.mem := by
    rw [hx.stack]
    exact hx.locals.frame
  have known := hx.know (0, 8, s.regs 1) (List.mem_append_right _ (.tail _ (.head _)))
  dsimp only at known
  rw [show s.regs 2 - word 176 + word 0 = s.regs 2 - word 176 from BitVec.add_zero _,
    ← hx.stack] at known
  have cell : readLE w.mem (x.regs 2) 8 = s.regs 1 := by
    refine Eq.trans ?_ known
    refine Spend.read_same (a := x.regs 2) (size := 8) (off := 0) (count := 8)
      (fun i hi => ?_) (Nat.le_refl 8) |> fun eq => by simpa [word] using eq
    exact reply.kept _ (whole.used.area.2 i (by dsimp only; omega))
  have total : GoLocals writerAssert p H ⟨s.regs 2 - word 176, D - 176, 192⟩ (s.regs 27) I s.mem
      s.mem segwitArea [] _ x.mem :=
    ({ hx.locals with effect := hu.effect.trans hx.locals.effect } : GoLocals _ _ _ _ _ _ _ _ _
      (checked s.mem (s.regs 10) o ++ segwitSaved (s.regs 1) (s.regs 10)) _ _).forget
        (List.forall_mem_nil _)
  have effect := (total.higher (k := 176) (a := ⟨s.regs 2, D, 16⟩) (area := [(8, 8)]) (l := [])
    frame (by dsimp only; omega)).effect
  refine RV64.Served.block (segwitBack (reply.frame whole) (texts _ (.head _))
      (reply.back.1.trans x1) reply.back.2.1 (reply.back.2.2.trans hx.thread) cell even)
    fun y ⟨ypc, y2, y27, y10, ym⟩ => .done ⟨⟨ypc, ?_, y27⟩, by rw [y10]; exact reply.bit, ?_, ?_⟩
  · rw [y2, hx.stack]
    exact BitVec.sub_add_cancel _ _
  · have grown := effect.grown.trans reply.grown
    rw [ym]
    refine ⟨grown.live, ?_⟩
    have := grown.room
    omega
  intro b safe off
  rw [ym, reply.kept b (by
    rw [hx.stack]
    exact frame.held.safe (safe.grown effect.grown) (by dsimp only; omega))]
  refine effect.kept b safe fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  exact off

end BtcLean.Impl.ISA.RV64.WitnessVerify
