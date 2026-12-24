import BtcLean.Impl.ISA.RV64.BranchHash

/-!
  # The branch hash of btcd on RV64

  This module joins the blocks of tapBranchHash with the calls between them.

  Checked claims:
  * For two nodes of 32 bytes the function writes the BIP341 branch hash to
    the result area of its caller.
  * It changes only its result area, its spill slots, the unused stack and
    free heap memory.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The heap that the hash of a pair of nodes takes at most. -/
def pairCost (H : GoHeap) (fee : Nat) : Nat := H.charge 64 + fee

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link a b : Word}
  {D depth e fee cost most : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {left right : List UInt8}

/-- After the tagged hash the function copies the hash twice and returns. -/
theorem branchFinish (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : InBranch p H sp g depth I start first (branch + 354) l cost s) (at_ : (0, 8, link) ∈ l)
    (even : link &&& ~~~1 = link) (own : GoOwned p H ⟨sp, depth, 296⟩ I (s.regs 10) 32 s.mem) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 208 ∧ t.regs 27 = g ∧
      ShaReply.argument t.mem (sp + 216) 32 = ShaReply.argument s.mem (s.regs 10) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 296⟩ g I start first branchArea [] cost t.mem := by
  have h := h.forget (l' := [(0, 8, link)]) (by simpa using at_)
  refine (branchReply code h rfl).next fun t ⟨ht, t10, t7, t6, tm⟩ => ?_
  refine (ht.copied (code.part 362 (by decide) (by decide) (by decide +kernel)) ByteLoop.roundReply
    t10
    t7 t6 own.read (own.frame (off := 56) (l := 32) h.locals.frame
      (by change 56 + 32 ≤ 296; decide)) (of_decide_eq_true rfl) (by decide)
    (by decide)).next fun u ⟨hu, _⟩ => ?_
  refine (branchResult code hu).next fun v ⟨hv, v8, v7, v6, vm⟩ => ?_
  refine (hv.moved (code.part 444 (by decide) (by decide) (by decide +kernel)) ByteLoop.roundLocal
    v8 v7
    v6 (.inr (by decide)) (by decide) (of_decide_eq_true rfl) (by decide) (by decide)).next
    fun w ⟨hw, same, _⟩ => ?_
  refine (branchLeave code hw (by simp) even).next fun x ⟨pc, x2, x27, xm⟩ =>
    ⟨x, .refl, pc, x2, x27, ?_, ?_⟩
  · rw [xm]
    refine same.trans (argument_words fun i hi => ?_)
    refine (quad_words (fun f mem => hv.locals.holds f (List.mem_append_left _ mem)) i hi).trans ?_
    rw [tm]
  rw [xm]
  exact hw.locals.forget (List.forall_mem_nil _)

/-- After the comparison the function hashes the two nodes in their order. -/
theorem branchPair (tools : TreeTools p lib H I start e fee most) (deep : e ≤ depth)
    (h : InBranch p H sp g depth I start first (branch + 134) [(0, 8, link)] cost s)
    (sizes : s.regs 5 = 32 ∧ s.regs 6 = 32) (second : s.regs 7 = b) (one : s.regs 8 = a)
    (spanA : Span (fun x => p.readable x ∧ I x) a 32)
    (spanB : Span (fun x => p.readable x ∧ I x) b 32)
    (bytesA : ShaReply.argument start a 32 = left) (bytesB : ShaReply.argument start b 32 = right)
    (even : link &&& ~~~1 = link) (short : 64 ≤ most)
    (room : cost + pairCost H fee ≤ H.room first) :
    Served p lib (fun t => t.pc = link ∧ t.regs 2 = sp + 208 ∧ t.regs 27 = g ∧
      ShaReply.argument t.mem (sp + 216) 32 = Secp256k1.taggedHash "TapBranch" (left ++ right) ∧
      GoLocals writerAssert p H ⟨sp, depth, 296⟩ g I start first branchArea []
      (cost + pairCost H fee)
        t.mem) s := by
  unfold pairCost at room ⊢
  have code := tools.texts (branch, btcdRV64TapBranchHash) (by simp [treeTexts])
  refine .block (branchSlice code h sizes second one) fun t ⟨ht, t1, t10, t11, t12⟩ => ?_
  refine ht.slice tools deep t1 (by decide) t10 t11 t12 short (by omega) (of_decide_eq_true rfl)
    (by decide) (by decide) fun t o t10 own ht => ?_
  refine .block (branchFirst code ht.restart t10) fun u ⟨hu, u1, u10, u11, u12⟩ => ?_
  have own := (ht.keeps hu own (by decide)).1
  have hu := ht.resume hu
  refine hu.move tools u1 (by decide) own (off := 0) (n := 32) (u10.trans (BitVec.add_zero _).symm)
    u11 u12 (by decide) (by decide) (spanA.mono fun _ h => h.1) fun t ht own copied _ => ?_
  have gotA : ShaReply.argument t.mem o 32 = left := by
    rw [show o + word 0 = o from BitVec.add_zero _] at copied
    exact copied.trans ((hu.locals.frame.argument (len := 32) (spanA.mono fun _ h => h.2)).trans
      bytesA)
  refine .block (branchSecond code ht.restart) fun u ⟨hu, u1, u10, u11, u12⟩ => ?_
  have ⟨own, same⟩ := ht.keeps hu own (by decide)
  have gotA := (same 32 (by decide) (by decide)).trans gotA
  have hu := ht.resume hu
  refine hu.move tools u1 (by decide) own (off := 32) (n := 32) u10 u11 u12 (by decide) (by decide)
    (spanB.mono fun _ h => h.1) fun t ht own copied kept => ?_
  have gotB : ShaReply.argument t.mem (o + word 32) 32 = right :=
    copied.trans ((hu.locals.frame.argument (len := 32) (spanB.mono fun _ h => h.2)).trans bytesB)
  have gotA : ShaReply.argument t.mem o 32 = left := by
    refine Eq.trans ?_ gotA
    unfold ShaReply.argument
    congr 1
    funext i
    exact congrArg UInt8.ofBitVec (kept i.val i.isLt)
  have both : ShaReply.argument t.mem o 64 = left ++ right := by
    rw [← gotA, ← gotB]
    exact Core.Bip143.argument_add t.mem o 32 32 (by decide)
  have size : (left ++ right).length = 64 := by
    rw [← both, ShaReply.argument, List.length_ofFn]
    rfl
  refine .block (branchMessage code (tools.tags .branch).1 ht.restart)
    fun u ⟨hu, u1, u10, u11, u13, u14, u15⟩ => ?_
  have ⟨own, same⟩ := ht.keeps hu own (by decide)
  have both := (same 64 (by decide) (by decide)).trans both
  have hu := ht.resume hu
  refine hu.tagged tools .branch deep (msg := left ++ right) u1 (by decide) u10 u11 u13 ⟨u14, u15⟩
    (off := 184) (by decide) (by decide) (by decide) (.head _)
    (by rw [size]; exact .tail _ (.tail _ (.head _)))
    (.tail _ (.head _)) (by rw [size]; decide) (own _ (.head _)).1 (by rw [size])
    (by rw [size]; exact both)
    (by rw [size]; exact short) (of_decide_eq_true rfl) (by decide) (by omega) fun v hv fresh _ hash
    => ?_
  refine .block (branchFinish code hv (by simp) even fresh)
    fun w ⟨wpc, w2, w27, bytes, locals⟩ => .done ⟨wpc, w2, w27, bytes.trans hash, ?_⟩
  exact locals.weaken (by omega)

/-- The function writes the branch hash to the result area. -/
theorem branchRun (tools : TreeTools p lib H I s.mem e fee most) (pc : s.pc = branch)
    (frame : GoFrame p H ⟨s.regs 2, D, 88⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 208 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (one : SliceArg p H ⟨s.regs 2, D, 88⟩ s.mem (s.regs 10) (s.regs 11) (s.regs 12) left)
    (two : SliceArg p H ⟨s.regs 2, D, 88⟩ s.mem (s.regs 13) (s.regs 14) (s.regs 15) right)
    (sizes : left.length = 32 ∧ right.length = 32) (short : 64 ≤ most)
    (room : pairCost H fee ≤ H.room s.mem) :
    Served p lib (Hashed p H 80 (Script.Taproot.tapBranchHash left right) (pairCost H fee) s) s :=
    by
  -- Both nodes become inputs of the function.
  have sourceA := one.source
  have sourceB := two.source
  have lenA := one.size
  have lenB := two.size
  rw [sizes.1] at sourceA lenA
  rw [sizes.2] at sourceB lenB
  have wide : GoFrame p H ⟨s.regs 2, D, 88⟩ (s.regs 27)
      (Among I [(s.regs 10, 32), (s.regs 13, 32)]) s.mem s.mem := frame.sources fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact sourceA
    exact sourceB
  have tools : TreeTools p lib H (Among I [(s.regs 10, 32), (s.regs 13, 32)]) s.mem e fee most :=
    tools.widen frame
  have dataA := Among.span (I := I) (os := [(s.regs 10, 32), (s.regs 13, 32)])
    (r := (s.regs 10, 32)) sourceA.1 (.head _)
  have dataB := Among.span (I := I) (os := [(s.regs 10, 32), (s.regs 13, 32)])
    (r := (s.regs 13, 32)) sourceB.1 (.tail _ (.head _))
  generalize Among I [(s.regs 10, 32), (s.regs 13, 32)] = J at *
  have code := tools.texts (branch, btcdRV64TapBranchHash) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 88⟩ (s.regs 27) J s.mem s.mem [(8, 80)] [] 0
      s.mem := ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (branchEnter code base (by omega) pc rfl rfl rfl rfl lenA rfl lenB)
    fun t ⟨ht, t5, t6, keep⟩ => ?_
  refine .block (ht.wiped (code.part 68 (by decide) (by decide) (by decide +kernel)) t5 t6
    (of_decide_eq_true rfl) (by decide) (by decide)) fun u ⟨hu, same⟩ => ?_
  refine .block (branchCompare code hu) fun v ⟨hv, v1, vm, regs⟩ => ?_
  have args (k : Nat) (low : 10 ≤ k) (high : k ≤ 15) : v.regs k = s.regs k :=
    (regs k low high).trans ((same k (by omega)).trans (keep k low high))
  refine hv.hop (hopCompare (tools.texts _ (by simp [treeTexts]))) fun w hw regs wm => ?_
  have inner := hw.locals.frame
  have args (k : Nat) (low : 10 ≤ k := by decide) (high : k ≤ 15 := by decide) :
      w.regs k = s.regs k := (regs k (by omega)).trans (args k low high)
  have w1 := (regs 1 (by decide)).trans v1
  have slice {ptr len cap : Word} {bytes : List UInt8}
      (arg : SliceArg p H ⟨s.regs 2, D, 88⟩ s.mem ptr len cap bytes) (size : bytes.length = 32)
      (span : Span (fun x => p.readable x ∧ J x) ptr 32) :
      SliceArg p H ⟨w.regs 2, e, 8⟩ w.mem ptr len cap bytes := by
    refine ⟨arg.size, arg.room, ?_, ?_⟩
    · rw [hw.stack, size]
      exact (Source.input inner (span.mono fun _ h => h.1) (span.mono fun _ h => h.2)).enter inner
        (by dsimp only; omega) (by dsimp only; decide)
    refine (inner.argument ?_).trans arg.bytes
    rw [arg.length, size]
    exact span.mono fun _ h => h.2
  refine (tools.calls.compare J s.mem left right w (hw.enter (code := btcdRV64BytesCompare)
    (tools.texts _ (by simp [treeTexts])) w1 (by decide) (by omega) (by decide))
    (by rw [args 10, args 11, args 12]; exact slice one sizes.1 dataA)
    (by rw [args 13, args 14, args 15]; exact slice two sizes.2 dataB) (by omega) (by omega)).run
    fun t ⟨back, larger, effect⟩ => ?_
  have ht := hw.reply (n := 0) w1 back (effect.mono fun _ no => by cases no)
    (of_decide_eq_true rfl) (by decide) (by decide)
  refine .block (branchSort code ht) fun u ⟨hu, u5, u6, u7, u8⟩ => ?_
  have bytesA : ShaReply.argument s.mem (s.regs 10) 32 = left := by
    rw [← one.bytes, lenA]
    rfl
  have bytesB : ShaReply.argument s.mem (s.regs 13) 32 = right := by
    rw [← two.bytes, lenB]
    rfl
  have finish {hash : List UInt8} {t : State} (done : t.pc = s.regs 1 ∧
      t.regs 2 = s.regs 2 - word 208 + 208 ∧ t.regs 27 = s.regs 27 ∧
      ShaReply.argument t.mem (s.regs 2 - word 208 + 216) 32 = hash ∧
      GoLocals writerAssert p H ⟨s.regs 2 - word 208, D - 208, 296⟩ (s.regs 27) J s.mem s.mem
        branchArea [] (0 + 0 + pairCost H fee) t.mem) : Hashed p H 80 hash (pairCost H fee) s t :=
        by
    obtain ⟨tpc, t2, t27, bytes, locals⟩ := done
    refine ⟨⟨tpc, t2.trans (BitVec.sub_add_cancel _ _), t27⟩, ?_, ?_⟩
    · rw [show s.regs 2 + 8 = s.regs 2 - word 208 + 216 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      exact bytes
    exact ((locals.weaken (more := pairCost H fee) (by omega)).higher (k := 208)
      (a := ⟨s.regs 2, D, 88⟩) (area := [(8, 80)]) (l := []) wide (by dsimp only; omega)).effect
  unfold Script.Taproot.tapBranchHash
  by_cases swap : Script.Taproot.bytesLe left right = false
  · rw [ite_eq_left (larger.mpr swap)] at u7 u8
    rw [ite_eq_right (by simp [swap])]
    exact (branchPair tools (by omega) hu ⟨u5, u6⟩ u7 u8 dataB dataA bytesB bytesA even short
      (by omega)).bind fun t done => .done (finish done)
  rw [ite_eq_right fun h => swap (larger.mp h)] at u7 u8
  rw [ite_eq_left (by simpa using swap)]
  exact (branchPair tools (by omega) hu ⟨u5, u6⟩ u7 u8 dataA dataB bytesA bytesB even short
    (by omega)).bind fun t done => .done (finish done)

end BtcLean.Impl.ISA.RV64.Taproot
