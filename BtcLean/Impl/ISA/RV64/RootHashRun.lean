import BtcLean.Impl.ISA.RV64.BranchHashRun
import BtcLean.Impl.ISA.RV64.RootHash
import BtcLean.Impl.ISA.TaprootPath

/-!
  # The Merkle root of btcd on RV64

  This module joins the blocks of tapscriptRootHash with the leaf hash and
  the branch hash.

  Checked claims:
  * The function returns the root that the reference reaches from the leaf hash
    along the nodes of the proof.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (merkleRootOfPath tapLeafHash)

set_option maxRecDepth 32768

/-- The heap that the root of a proof with `n` nodes takes at most. -/
def rootCost (H : GoHeap) (fee n : Nat) : Nat := H.charge 32 + leafCost H fee + n * pairCost H fee

/-- The return of the function: a new slice with the root. -/
def Rooted (p : Permissions) (H : GoHeap) (hash : List UInt8) (cost : Nat) (s t : State) : Prop :=
  Back s t ∧ t.regs 11 = 32 ∧ t.regs 12 = 32 ∧ Span p.readable (t.regs 10) 32 ∧
    Span p.writable (t.regs 10) 32 ∧ (∀ i, i < 32 → ¬H.live s.mem (t.regs 10 + word i)) ∧
    (∀ i, i < 32 → H.live t.mem (t.regs 10 + word i)) ∧
    ShaReply.argument t.mem (t.regs 10) 32 = hash ∧
    GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 56)] cost s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link kind src cap o : Word}
  {D depth e fee cost most i n : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {l : Fields} {r : Nat → Word} {leafHash proof script : List UInt8} {v : UInt8}

/-- The loop hashes in the nodes of the proof. -/
theorem rootLoop (tools : TreeTools p lib H I start e fee most) (deep : 8 ≤ e ∧ e + 208 ≤ depth)
    (h : InRoot p H sp g depth I start first (root + 312) (rootFields link o src cap (word n))
      (cost + i * pairCost H fee) s) (counts : s.regs 5 = word n ∧ s.regs 6 = word i) (le : i ≤ n)
    (small : 32 * n < 2 ^ 63) (roomy : 32 * n ≤ cap.toNat)
    (own : GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first s.mem [(o, 32)])
    (bytes : ShaReply.argument s.mem o 32 = merkleRootOfPath leafHash (proofNodes proof i))
    (leafSize : leafHash.length = 32) (size : proof.length = 32 * n)
    (span : Span (fun x => p.readable x ∧ I x) src (32 * n))
    (held : ShaReply.argument start src (word (32 * n)) = proof)
    (even : link &&& ~~~1 = link) (short : 64 ≤ most)
    (room : cost + n * pairCost H fee ≤ H.room first) :
    Served p lib (fun t => t.pc = link ∧ t.regs 2 = sp + 112 ∧ t.regs 27 = g ∧ t.regs 10 = o ∧
      t.regs 11 = 32 ∧ t.regs 12 = 32 ∧
      GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first t.mem [(o, 32)] ∧
      ShaReply.argument t.mem o 32 = merkleRootOfPath leafHash (proofNodes proof n) ∧
      GoLocals writerAssert p H ⟨sp, depth, 176⟩ g I start first rootArea []
        (cost + n * pairCost H fee) t.mem) s := by
  have code := tools.texts (root, btcdRV64TapscriptRootHash) (by simp [treeTexts])
  induction left : n - i generalizing i s with
  | zero =>
    obtain rfl : i = n := by omega
    refine .block (rootLeave code h counts even) fun t ⟨tpc, t2, t27, t10, t11, t12, tm⟩ =>
      .done ⟨tpc, t2, t27, t10, t11, t12, ?_, ?_, ?_⟩ <;> rw [tm]
    · exact own
    · exact bytes
    exact h.locals.forget (List.forall_mem_nil _)
  | succ k ih =>
    have more : i < n := by omega
    have bound : i * pairCost H fee + pairCost H fee ≤ n * pairCost H fee := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ more
    refine .block (rootNode code h.restart counts more small roomy)
      fun t ⟨ht, t1, t10, t11, t12, t13, t14, t15⟩ => ?_
    have ⟨own, same⟩ := h.keeps ht own (by decide)
    have bytes := (same 32 (by decide) (by decide)).trans bytes
    have ht := h.resume ht
    have frame := ht.locals.frame
    have grown := ht.locals.effect.grown
    have node := span.field (32 * i) 32 (by omega)
    have inner := frame.enter (d := depth) (top := 88) (Nat.le_refl _) (by dsimp only; decide)
    have owned := (own _ (List.mem_singleton_self _)).1
    have width : (word (32 * i)).toNat = 32 * i := Nat.mod_eq_of_lt (by omega)
    have wide : (merkleRootOfPath leafHash (proofNodes proof i)).length = 32 :=
      Script.Taproot.merkleRootOfPath_length_of_length _ leafSize
    refine (branchRun (D := depth) (tools.now frame) ht.pc
      (by rw [ht.stack, ht.thread]; exact inner.rebase) ht.locals.cached (by omega)
      (by rw [t1]; decide) (left := merkleRootOfPath leafHash (proofNodes proof i))
      (right := (proof.drop (32 * i)).take 32)
      ⟨?_, ?_, ?_, by rw [t10, t11]; exact bytes⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, node_length size more⟩ short
      (by have := grown.room; omega)).bind fun u ⟨back, hash, effect⟩ => ?_
    · rw [t11, wide]
      rfl
    · rw [t12, wide]
      decide
    · rw [ht.stack, t10, wide]
      exact (Source.owned owned).enter frame (Nat.le_refl _) (by dsimp only; decide)
    · rw [t14, node_length size more]
      rfl
    · rw [t15, node_length size more, BitVec.toNat_sub, width]
      omega
    · rw [ht.stack, t13, node_length size more]
      exact (Source.input frame (node.mono fun _ h => h.1) (node.mono fun _ h => h.2)).enter frame
        (Nat.le_refl _) (by dsimp only; decide)
    · rw [t13, t14]
      exact (frame.argument (len := 32) (node.mono fun _ h => h.2)).trans
        (node_bytes size (by omega) more held)
    · exact wide
    have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
    rw [ht.stack] at hash
    have own : GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first u.mem [(o, 32)] := fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact ⟨owned.after effect.grown, (own _ one).2⟩
    refine RV64.Served.block (rootKeep code hu (.tail _ (.tail _ (.head _))))
      fun t ⟨ht, t10, t7, t6, tm⟩ => ?_
    refine RV64.Served.block (ht.sent (code.part 232 (by decide) (by decide) (by decide +kernel))
      ByteLoop.roundLow t7 t10 t6 (by rw [tm]; exact own) (by decide)) fun w ⟨hw, own, bytes⟩ => ?_
    refine RV64.Served.block (rootNext code hw) fun x ⟨hx, x5, x6, xm⟩ => ?_
    refine ih (hx.weaken ?_) ⟨x5, x6⟩ (by omega) (by rw [xm]; exact own) ?_ (by omega)
    · rw [Nat.succ_mul]
      omega
    rw [xm, bytes, tm, merkleRoot_succ]
    exact hash

/-- The function returns the root of the tree that the proof describes. -/
theorem rootRun (tools : TreeTools p lib H I s.mem e fee most) (pc : s.pc = root)
    (frame : GoFrame p H ⟨s.regs 2, D, 64⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 320 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (kind : UInt8.ofBitVec ((s.regs 10).truncate 8) = v)
    (path : SliceArg p H ⟨s.regs 2, D, 64⟩ s.mem (s.regs 11) (s.regs 12) (s.regs 13) proof)
    (size : proof.length = 32 * n) (small : 32 * n < 2 ^ 63)
    (code : SliceArg p H ⟨s.regs 2, D, 64⟩ s.mem (s.regs 14) (s.regs 15) (s.regs 16) script)
    (short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (room : rootCost H fee n ≤ H.room s.mem) :
    Served p lib (Rooted p H
      (merkleRootOfPath (tapLeafHash v script) (proofNodes proof n)) (rootCost H fee n) s) s := by
  -- The proof and the script become inputs of the function.
  have pathSource := path.source
  have pathLen := path.size
  have pathRoom := path.room
  rw [size] at pathSource pathLen pathRoom
  obtain ⟨os, list⟩ : ∃ os, os = [(s.regs 11, 32 * n), (s.regs 14, script.length)] := ⟨_, rfl⟩
  have wide : GoFrame p H ⟨s.regs 2, D, 64⟩ (s.regs 27) (Among I os) s.mem s.mem :=
    frame.sources fun r mem => by
      simp only [list, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact pathSource
      exact code.source
  have wider : TreeTools p lib H (Among I os) s.mem e fee most := tools.widen frame
  have span := Among.span (I := I) (os := os) (r := (s.regs 11, 32 * n)) pathSource.1
    (by rw [list]; exact .head _)
  have data := Among.span (I := I) (os := os) (r := (s.regs 14, script.length)) code.source.1
    (by rw [list]; exact .tail _ (.head _))
  unfold rootCost at room ⊢
  have text := wider.texts (root, btcdRV64TapscriptRootHash) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 64⟩ (s.regs 27) (Among I os) s.mem s.mem
      [(8, 56)] [] 0 s.mem :=
    ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (rootEnter text base (by omega) pc rfl rfl rfl rfl) fun t ⟨ht, t1, t10⟩ => ?_
  refine ht.make wider.base.texts .hash (wider.base.types .hash) wider.base.makes (by omega)
    t1 (by decide) t10 (of_decide_eq_true rfl) (by change 0 + H.charge 32 ≤ _; omega)
    (fun t o t10 _ own _ _ _ ht => ?_) (by decide) (by decide)
  refine .block (rootLeaf text ht.restart t10) fun u ⟨hu, u1, u10, u11, u12, u13⟩ => ?_
  have own := (ht.keeps (N := 32) hu own (by decide)).1
  have hu := ht.resume hu
  have inner := hu.locals.frame
  have grown := hu.locals.effect.grown
  have script_ : SliceArg p H ⟨u.regs 2, D - 112, 72⟩ u.mem (u.regs 11) (u.regs 12) (u.regs 13)
      script := by
    rw [hu.stack, u11, u12, u13]
    exact ⟨code.size, code.room,
      (Source.input inner (data.mono fun _ h => h.1) (data.mono fun _ h => h.2)).enter inner
        (Nat.le_refl _) (by dsimp only; decide),
      (inner.argument (by rw [code.length]; exact data.mono fun _ h => h.2)).trans code.bytes⟩
  have charge : GoType.hash.size = 32 := rfl
  rw [charge] at hu grown
  refine (leafRun (D := D - 112) (v := v) (wider.now inner) hu.pc (by
      rw [hu.stack, hu.thread]
      exact (inner.enter (d := D - 112) (top := 72) (Nat.le_refl _)
        (by dsimp only; decide)).rebase) hu.locals.cached (by omega) (by rw [u1]; decide) (by
      rw [u10, ← kind]
      refine congrArg UInt8.ofBitVec ?_
      generalize s.regs 10 = x
      bv_decide) script_ short.2 (by have := grown.room; omega)).bind
    fun w ⟨back, hash, effect⟩ => ?_
  have hw := hu.reply u1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  rw [hu.stack] at hash
  have owned := (own _ (List.mem_singleton_self _)).1
  have own : GoLocals.Fresh p H ⟨s.regs 2 - word 112, D - 112, 176⟩ (Among I os) s.mem w.mem
      [(o, 32)] := fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨owned.after effect.grown, (own _ one).2⟩
  refine RV64.Served.block (rootStore text hw (.head _)) fun t ⟨ht, t10, t7, t6, tm⟩ => ?_
  refine RV64.Served.block (ht.sent (text.part 110 (by decide) (by decide) (by decide +kernel))
    ByteLoop.roundLow t7 t10 t6 (by rw [tm]; exact own) (by decide)) fun x ⟨hx, own, bytes⟩ => ?_
  rw [pathLen] at hx
  refine RV64.Served.block (rootCount text hx.restart small) fun y ⟨hy, y5, y6⟩ => ?_
  have ⟨own, same⟩ := hx.keeps hy own (by decide)
  have hy := hx.resume hy
  have begin_ : ShaReply.argument y.mem o 32 =
      merkleRootOfPath (tapLeafHash v script) (proofNodes proof 0) := by
    refine (same 32 (by decide) (by decide)).trans (bytes.trans ?_)
    rw [tm]
    exact hash
  refine (rootLoop (i := 0) (cost := H.charge 32 + leafCost H fee) wider (by omega)
    (hy.weaken (by omega)) ⟨y5, y6⟩ (Nat.zero_le _) small
    pathRoom own begin_ (Script.Taproot.tapLeafHash_length _ _) size span
    (by rw [← pathLen]; exact path.bytes) even short.1 (by omega)).bind
    fun z ⟨zpc, z2, z27, z10, z11, z12, own, bytes, locals⟩ => .done ?_
  have done := (own _ (List.mem_singleton_self _)).1
  have free := (own _ (List.mem_singleton_self _)).2
  refine ⟨⟨zpc, z2.trans (BitVec.sub_add_cancel _ _), z27⟩, z11, z12, ?_, ?_, ?_, ?_,
    by rw [z10]; exact bytes, ?_⟩ <;> try rw [z10]
  · exact done.read
  · exact done.write
  · exact free
  · exact fun i hi => (done.safe.2 i hi).live
  exact ((locals.weaken (more := H.charge 32 + leafCost H fee + n * pairCost H fee)
    (by omega)).higher (k := 112) (a := ⟨s.regs 2, D, 64⟩) (area := [(8, 56)]) (l := []) wide
      (by dsimp only; omega)).effect

end BtcLean.Impl.ISA.RV64.Taproot
