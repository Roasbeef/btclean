import BtcLean.Impl.ISA.RV64.BaseVerifyAnswer
import BtcLean.Impl.ISA.RV64.ExecuteProofInvoke
import BtcLean.Impl.ISA.RV64.ExecuteProofLeave
import BtcLean.Impl.ISA.RV64.ExecuteProofRoute
import BtcLean.Impl.ISA.RV64.MultisigHashSite
import BtcLean.Impl.ISA.RV64.OpCheckSigPops

/-!
  # The signature check of btcd's RV64 opcodeCheckMultiSig

  The opcode puts the key, the signature and the digest into a record in its
  frame. Then it calls CheckSignature, which calls the secp256k1 package.

  Checked claims:
  * From the call to its return, the opcode receives the ECDSA verdict, and
    only the argument slots and unused memory change.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp link msgAt : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e : Nat}
  {flags : Script.Flags} {script msg : List UInt8} {start m : Memory} {s : State} {key sig : Item}

/-- The words of the record. -/
def recordWords (key sig : Item) (msgAt : Word) : List (Nat × Word) :=
  [(416, 0), (424, key.ptr), (432, word key.bytes.length), (440, word key.cap), (448, sig.ptr),
    (456, word (sig.bytes.length - 1)), (464, word sig.cap), (496, msgAt), (504, 32), (512, 32)]

/-- A shorter slice of an item. -/
theorem drop_last (at_ : sig.At p I start) :
    Span (Seen p I) sig.ptr sig.bytes.dropLast.length ∧
      ∀ i (hi : i < sig.bytes.dropLast.length),
        start (sig.ptr + word i) = sig.bytes.dropLast[i].toBitVec := by
  have less : sig.bytes.dropLast.length ≤ sig.bytes.length := by
    rw [List.length_dropLast]
    omega
  exact ⟨⟨at_.1.1.trans' (by omega), fun i hi => at_.1.2 i (by omega)⟩, fun i hi => by
    rw [List.getElem_dropLast]
    exact at_.2.1 i (by omega)⟩

/-- The first byte of a zero word. -/
theorem zero_byte {a : Word} (zero : readLE m a 8 = 0) : readLE m a 1 = 0 := by
  have first : readLE m a 1 = readLE m a 8 &&& 0xff := by
    simp only [readLE]
    generalize m (a + BitVec.ofNat 64 0) = b0
    generalize m (a + BitVec.ofNat 64 1) = b1
    generalize m (a + BitVec.ofNat 64 2) = b2
    generalize m (a + BitVec.ofNat 64 3) = b3
    generalize m (a + BitVec.ofNat 64 4) = b4
    generalize m (a + BitVec.ofNat 64 5) = b5
    generalize m (a + BitVec.ofNat 64 6) = b6
    generalize m (a + BitVec.ofNat 64 7) = b7
    bv_decide
  rw [first, zero]
  rfl

/-- Every run from CheckSignature returns the ECDSA verdict for the record. -/
theorem check_run (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (f : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start s.mem)
    (pc : s.pc = btcdRV64CheckSignatureBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread)
    (cache : s.regs 10 = 0) (arg : s.regs 11 = sp + 416)
    (record : FrameWords s.mem sp (recordWords key sig msgAt)) (keyAt : key.At p I start)
    (sigAt : sig.At p I start) (size : msg.length = 32) (stored : Deletion.Stored msgAt msg s.mem)
    (source : Source p H ⟨sp, depth, 648⟩ s.mem msgAt 32) (room : V.fee ≤ H.room s.mem)
    (verifies : Ecdsa.Verifies p lib H V) :
    Served p lib (fun t => t.pc = link ∧ t.regs 2 = sp ∧ t.regs 27 = c.thread ∧
      t.regs 10 &&& 0xff = BaseVerify.verdict key.bytes sig.bytes.dropLast msg ∧
      GoSpent H sp [] V.fee s.mem t.mem) s := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at f pc back stack thread cache arg record stored source room
  subst pc
  have deep := frame.deep.1
  have hash := frame.hash
  have low := f.held.deep
  dsimp only at deep low
  have high := (f.held.base f.held.write).1
  dsimp only at high
  -- The two frames below the opcode.
  obtain ⟨b, base⟩ : ∃ b, b = sp - word 104 := ⟨_, rfl⟩
  have up : b + word 104 = sp := by rw [base]; exact BitVec.sub_add_cancel _ _
  have down : b.toNat = sp.toNat - 104 := by rw [base]; exact StackArea.below_nat (by omega)
  have near : sp = b + 80 + 24 := by rw [← up, BitVec.add_assoc]; rfl
  have g : GoFrame p H ⟨b, V.depth, 112⟩ c.thread I start m := by
    rw [base]
    exact f.callee (k := 104) (d := V.depth) (top := 112) (by dsimp only; omega)
      (by dsimp only; omega) rfl
  have write {off : Nat} (fits : off + 8 ≤ 104) (even : off % 8 = 0) :
      DataAccess p.writable (b + word off) 8 := by
    refine ⟨?_, g.held.high g.held.write (by dsimp only; omega)⟩
    have := g.aligned
    dsimp only at this
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have code (t) (mem : t ∈ BaseVerify.texts) : Linked p I start t :=
    env.text t (List.mem_append_right _ mem)
  have route := code (btcdRV64CheckSignatureBase, btcdRV64CheckSignature) (.tail _ (.head _))
  have check := code (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck)
    (.tail _ (.tail _ (.head _)))
  have guard : DataAccess p.readable (c.thread + 16) 8 := ⟨f.guard.1, f.guard.2.1⟩
  have limit : (readLE start (c.thread + 16) 8).toNat + depth ≤ sp.toNat := f.bound
  -- CheckSignature sees that there is no cache.
  refine .block (proofRoute (sp := b + 80) (r := r) (route.now f) route.1
    (by rw [thread]; exact guard)
    (by rw [thread, f.read f.guard.2.2, stack]; omega) (stack.trans near)
    (by rw [BitVec.add_zero]; exact write (off := 80) (by decide) (by decide))
    (by
      rw [BitVec.add_zero]
      exact g.held.apart (off := 80) (n := 8) (route.2.1.mono g.off)
        (show 80 + 8 ≤ 112 by decide)) cache)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, a1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 a1 mem1
  subst pc1
  have inner1 : Changes [(b + word 0, 104)] m m1 := by
    rw [mem1, BitVec.add_zero]
    refine Changes.store (off := 80) (width := 8) (.head _) (by decide) ?_ _ _
    rw [BitVec.add_assoc]
    rfl
  have spent1 : GoSpent H b [(b + word 0, 104)] 0 m m1 :=
    GoSpent.slots (a := ⟨b, V.depth, 112⟩) g inner1 (show 0 + 104 ≤ 112 by decide) (.head _)
  have spare : ∀ x, I x → Outside [(b + word 0, 104)] x := fun x mem q one => by
    obtain rfl := List.mem_singleton.mp one
    exact g.held.off_high (g.off x mem) (show 0 + 104 ≤ 112 by decide)
  have g1' : GoFrame p H ⟨b, V.depth, 112⟩ c.thread I start m1 :=
    GoSpent.frame (a := ⟨b, V.depth, 112⟩) spent1 g spare
  -- The record lies above both frames.
  have apart : DisjointRead (b + word 0) 104 (sp + 416) 104 := by
    have := Segwit.gap_disjoint (sp := b) (b := 0) (k := 104) (c := 520) (n := 104) (by decide)
      (by decide) (by decide)
    rw [← up, BitVec.add_assoc]
    exact this
  have words (off : Nat) (fits : off + 8 ≤ 104) :
      readLE m1 (sp + 416 + BitVec.ofNat 64 off) 8 = readLE m (sp + 416 + BitVec.ofNat 64 off) 8 :=
    inner1.read (.single (apart.field off 8 fits))
  have own : Span p.readable (sp + 416) 104 :=
    f.held.high f.held.read (show 416 + 104 ≤ 648 by decide)
  have lined : (sp + 416).toNat % 8 = 0 := by
    have := f.aligned
    dsimp only at this
    rw [BitVec.toNat_add]
    simp only [BitVec.reduceToNat]
    omega
  have tag : readLE m1 (sp + 416) 1 = 0 := by
    have first : readLE m1 (sp + 416) 8 = 0 := by
      simpa using (words 0 (by decide)).trans (by simpa [word] using record.get (off := 416) rfl)
    exact zero_byte first
  have get {off : Nat} {v : Word} (fits : off + 8 ≤ 104) (found : (recordWords key sig msgAt).lookup
      (416 + off) = some v) : readLE m1 (sp + 416 + BitVec.ofNat 64 off) 8 = v := by
    refine (words off fits).trans (Eq.trans ?_ (record.get found))
    rw [BitVec.add_assoc, word, BitVec.ofNat_add]
    rfl
  -- verifySigCheck reads the tag and passes the three slices on.
  refine .block (proofInvoke (sp := b) (r := r1) (check.now g1') check.1
    (by rw [g1, thread]; exact guard)
    (by rw [g1, thread, g1'.read f.guard.2.2, sp1, BitVec.toNat_add]
        simp only [BitVec.reduceToNat]
        omega) sp1
    (by simpa [word] using write (off := 0) (by decide) (by decide))
    (by
      rw [BitVec.add_zero]
      simpa [word] using g.held.apart (off := 0) (n := 8) (check.2.1.mono g.off)
        (show 0 + 8 ≤ 112 by decide))
    (by rw [a1, arg]; exact own) (by rw [a1, arg]; exact lined)
    (by
      rw [a1, arg, BitVec.add_zero]
      exact fun j hj => (by decide : 8 ≤ 104).trans (by simpa [word] using apart j hj))
    (by rw [a1, arg]; exact tag))
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, mem2, k1, k2, k3, s1, s2, s3, d1, d2, d3⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 mem2 k1 k2 k3 s1 s2 s3 d1 d2 d3
  subst pc2
  rw [a1, arg] at k1 k2 k3 s1 s2 s3 d1 d2 d3
  have q1 := k1.trans (get (off := 8) (by decide) rfl)
  have q2 := k2.trans (get (off := 16) (by decide) rfl)
  have q3 := k3.trans (get (off := 24) (by decide) rfl)
  have q4 := s1.trans (get (off := 32) (by decide) rfl)
  have q5 := s2.trans (get (off := 40) (by decide) rfl)
  have q6 := s3.trans (get (off := 48) (by decide) rfl)
  have q7 := d1.trans (get (off := 80) (by decide) rfl)
  have q8 := d2.trans (get (off := 88) (by decide) rfl)
  have q9 := d3.trans (get (off := 96) (by decide) rfl)
  have inner2 : Changes [(b + word 0, 104)] m1 m2 := by
    rw [mem2, BitVec.add_zero]
    exact Changes.store (off := 0) (width := 8) (.head _) (by decide) (by simp) _ _
  have spent2 : GoSpent H b [(b + word 0, 104)] 0 m1 m2 :=
    GoSpent.slots (a := ⟨b, V.depth, 112⟩) g1' inner2 (show 0 + 104 ≤ 112 by decide) (.head _)
  have g2' : GoFrame p H ⟨b, V.depth, 112⟩ c.thread I start m2 :=
    GoSpent.frame (a := ⟨b, V.depth, 112⟩) spent2 g1' spare
  -- The two saved links.
  have both : m2 = Segwit.puts m b [(80, 8, link), (0, 8, btcdRV64CheckSignatureBase + 54)] := by
    rw [mem2, mem1, link1, back]
    simp [Segwit.puts, word]
  have g3 : GoFrame p H ⟨b, V.depth, 80⟩ c.thread I start m2 :=
    g2'.enter (d := V.depth) (top := 80) le_rfl (show 80 ≤ 112 by decide)
  -- Safe bytes of the opcode lie outside both frames.
  have above {x : Word} (safe : H.Safe sp m x) : 104 ≤ (x - b).toNat := by
    have place := x.isLt
    rw [BitVec.toNat_sub, down]
    rcases safe.high with small | big <;> omega
  have calm {x : Word} (safe : H.Safe sp m x) : m2 x = m x := by
    have out : Outside [(b + word 0, 104)] x := fun q one => by
      obtain rfl := List.mem_singleton.mp one
      simpa [word] using above safe
    exact (inner2 x out).trans (inner1 x out)
  have ecdsa := code (btcdRV64ECDSAVerifyBase, btcdRV64ECDSAVerify)
    (.tail _ (.tail _ (.tail _ (.head _))))
  have der := drop_last sigAt
  have less : sig.bytes.dropLast.length = sig.bytes.length - 1 := List.length_dropLast
  have msgSpan : Span (StackArea.Input p H ⟨b, V.depth, 80⟩ m2) msgAt 32 := by
    have low := source.callee f.held (k := 104) (d := V.depth) (top := 80)
      (by dsimp only; omega) (by dsimp only; omega)
    rw [StackArea.callee, ← base] at low
    exact ⟨low.1.1, fun i hi => ⟨low.1.2 i hi, low.2.2.2 i hi,
      ((low.2.1.2 i hi).grown spent1.grown).grown spent2.grown⟩⟩
  have entry : Ecdsa.Entry p H V ⟨b, c.thread, btcdRV64VerifySigCheckBase + 106⟩ key.bytes
      sig.bytes.dropLast msg ⟨btcdRV64ECDSAVerifyBase, r2, m2⟩ := {
    pc := rfl
    back := link2
    even := show (btcdRV64VerifySigCheckBase + 106 : Word) &&& ~~~1 =
      btcdRV64VerifySigCheckBase + 106 by decide
    stack := sp2
    thread := g2.trans (g1.trans thread)
    aligned := g3.aligned
    held := g3.held
    used := g3.used
    guard := ⟨g3.guard.1, seen_input g3 (guard_seen g3)⟩
    bound := by
      change (readLE m2 (c.thread + 16) 8).toNat + V.depth ≤ b.toNat
      rw [g3.read g3.guard.2.2]
      exact g3.bound
    barrier := ⟨seen_input g3 env.barrier.1,
      (g3.read (env.barrier.1.mono fun _ h => h.2)).trans env.barrier.2⟩
    code := ⟨ecdsa.1, ecdsa.now g3⟩
    image := fun x mem => by
      obtain ⟨seen, value⟩ := env.images.2 x mem
      exact ⟨⟨seen.1, g3.off x seen.2, g3.safe x seen.2⟩, (g3.same x seen.2).trans value⟩
    keyAt := by
      dsimp only
      rw [q1, q2, q3]
      exact ⟨rfl, by rw [word_nat (by have := keyAt.2.2.2.2; omega)]; exact keyAt.2.2.2,
        seen_input g3 keyAt.1, item_now g3 keyAt⟩
    derAt := by
      dsimp only
      rw [q4, q5, q6]
      have caps := sigAt.2.2.2
      exact ⟨by rw [less], by rw [word_nat (by omega)]; omega, seen_input g3 der.1,
        fun i hi => (g3.same _ (der.1.2 i hi).2).trans (der.2 i hi)⟩
    msgAt := by
      dsimp only
      rw [q7, q8, q9]
      exact ⟨by rw [size]; rfl, by rw [size]; decide, by rw [size]; exact msgSpan,
        fun i hi => (calm (source.2.1.2 i (size ▸ hi))).trans (stored i hi)⟩
    size := size
    limit := by
      have := keyAt.2.2.1
      have := sigAt.2.2.1
      omega
    room := by
      have one := spent1.grown.room
      have two := spent2.grown.room
      dsimp only at room ⊢
      omega }
  refine (verifies _ _ _ _ _ entry).bind fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3', bit, grown, kept⟩ => ?_
  dsimp only at pc3 sp3 g3' bit grown kept
  subst pc3
  change Served p lib _ _
  have spent3 : GoSpent H b [(b + word 8, 72)] V.fee m2 m3 :=
    ⟨grown, fun x safe off => kept x safe (off _ (.head _))⟩
  have g4 : GoFrame p H ⟨b, V.depth, 112⟩ c.thread I start m3 :=
    GoSpent.frame (a := ⟨b, V.depth, 112⟩) spent3 g2' fun x mem q one => by
      obtain rfl := List.mem_singleton.mp one
      exact g2'.held.off_high (g2'.off x mem) (show 8 + 72 ≤ 112 by decide)
  have hold (off : Nat) (fits : off + 8 ≤ 112) (gap : off + 8 ≤ 8 ∨ 80 ≤ off) :
      readLE m3 (b + word off) 8 = readLE m2 (b + word off) 8 :=
    spent3.read (g2'.slot fits) (.single (Segwit.gap_disjoint (by omega) (by omega) (by omega)))
  have saved {off : Nat} {v : Word} (found : Segwit.look off
      [(80, 8, link), (0, 8, btcdRV64CheckSignatureBase + 54)] none = some v) :
      readLE m2 (b + word off) 8 = v := by
    rw [both]
    exact Segwit.puts_new found
  have one : readLE m3 b 8 = btcdRV64CheckSignatureBase + 54 := by
    have := (hold 0 (by decide) (by decide)).trans (saved rfl)
    rwa [show b + word 0 = b from BitVec.add_zero _] at this
  have two : readLE m3 (b + 80) 8 = link := (hold 80 (by decide) (by decide)).trans (saved rfl)
  have access (off : Nat) (fits : off + 8 ≤ 112) (even : off % 8 = 0) :
      DataAccess p.readable (b + word off) 8 := by
    refine ⟨?_, g4.held.high g4.held.read fits⟩
    have := g4.aligned
    dsimp only at this
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  -- Both functions return the verdict.
  refine .block (OpCheckSig.returns_arrive (proofLeaveCheck (r := r3) (check.now g4) check.1 sp3 one
    (by decide) (by simpa [word] using access 0 (by decide) (by decide))))
    fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4', mem4, t10⟩ => ?_
  dsimp only at pc4 sp4 g4' mem4 t10
  subst pc4 mem4
  refine .block (OpCheckSig.returns_arrive (proofLeaveDispatch (r := r4) (route.now g4) route.1 sp4
    two even (access 80 (by decide) (by decide))))
    fun ⟨_, r5, m5⟩ ⟨pc5, sp5, g5, mem5, t10'⟩ => .done ?_
  dsimp only at pc5 sp5 g5 mem5 t10'
  subst mem5
  refine ⟨pc5, sp5.trans near.symm, g5.trans (g4'.trans g3'), ?_, ⟨?_, fun x safe _ => ?_⟩⟩
  · dsimp only
    rw [t10', t10]
    exact bit
  · have all := (spent1.grown.trans spent2.grown).trans grown
    rwa [Nat.zero_add] at all
  have lower : H.Safe b m2 x := by
    have := f.held.safe (k := 104) safe (by dsimp only; omega)
    dsimp only at this
    rw [← base] at this
    exact (this.grown spent1.grown).grown spent2.grown
  refine (kept x lower ?_).trans (calm safe)
  have := above safe
  have place := x.isLt
  rw [BitVec.toNat_sub] at this
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  simp only [BitVec.reduceToNat]
  omega

end BtcLean.Impl.ISA.RV64.Multisig
