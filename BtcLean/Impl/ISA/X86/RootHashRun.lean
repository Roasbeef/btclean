import BtcLean.Impl.ISA.TaprootPath
import BtcLean.Impl.ISA.X86.BranchHashRun
import BtcLean.Impl.ISA.X86.LeafHashRun
import BtcLean.Impl.ISA.X86.RootHash

/-!
  # The Merkle root of btcd on x86-64

  This module joins the blocks of tapscriptRootHash with the leaf hash and
  the branch hash.

  Checked claims:
  * The function returns the root that the reference reaches from the leaf hash
    along the nodes of the proof.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (merkleRootOfPath tapLeafHash)

set_option maxRecDepth 32768

/-- The return of the function: a new slice with the root. -/
def Rooted (p : Permissions) (H : GoHeap) (S g link : Word) (hash : List UInt8) (cost : Nat)
    (s t : State) : Prop :=
  Runs link S g t ∧ t.regs 3 = 32 ∧ t.regs 1 = 32 ∧ Span p.readable (t.regs 0) 32 ∧
    Span p.writable (t.regs 0) 32 ∧ (∀ i, i < 32 → ¬H.live s.mem (t.regs 0 + word i)) ∧
    (∀ i, i < 32 → H.live t.mem (t.regs 0 + word i)) ∧
    ShaReply.argument t.mem (t.regs 0) 32 = hash ∧
    GoEffect p writerAssert H S [(S, 56)] cost s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link kind src cap o : Word}
  {D depth e fee cost most i n : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {l : Fields} {r : Nat → Word} {leafHash proof script : List UInt8} {v : UInt8}

/-- The loop hashes in the nodes of the proof. -/
theorem rootLoop (tools : TreeTools p lib H I start e fee most) (deep : 8 ≤ e ∧ e + 224 ≤ depth)
    (h : InRoot p H sp g depth I start first (Runs (root + 249) sp g)
      (rootFields link o src cap (word n)) (cost + i * pairCost H fee) s)
    (counts : s.regs 0 = o ∧ s.regs 2 = word n ∧ s.regs 3 = word i) (le : i ≤ n)
    (small : 32 * n < 2 ^ 63) (roomy : 32 * n ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)
    (own : GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first s.mem [(o, 32)])
    (bytes : ShaReply.argument s.mem o 32 = merkleRootOfPath leafHash (proofNodes proof i))
    (leafSize : leafHash.length = 32) (size : proof.length = 32 * n)
    (span : Span (fun x => p.readable x ∧ I x) src (32 * n))
    (held : ShaReply.argument start src (word (32 * n)) = proof)
    (canonical : link.toNat < 2 ^ 47) (short : 64 ≤ most)
    (room : cost + n * pairCost H fee ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 120) g t ∧ t.regs 0 = o ∧
      t.regs 3 = 32 ∧ t.regs 1 = 32 ∧
      GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first t.mem [(o, 32)] ∧
      ShaReply.argument t.mem o 32 = merkleRootOfPath leafHash (proofNodes proof n) ∧
      GoLocals writerAssert p H ⟨sp, depth, 176⟩ g I start first rootArea []
        (cost + n * pairCost H fee) t.mem) s := by
  have user := tools.base.user
  have code := tools.texts (root, btcdAMD64TapscriptRootHash) (by simp [treeTexts])
  induction left : n - i generalizing i s with
  | zero =>
    obtain rfl : i = n := by omega
    refine .block (rootLeave user code h counts canonical) fun t ⟨run, t0, t3, t1, tm⟩ =>
      .done ⟨run, t0, t3, t1, ?_, ?_, ?_⟩ <;> rw [tm]
    · exact own
    · exact bytes
    exact h.locals.forget (List.forall_mem_nil _)
  | succ k ih =>
    have more : i < n := by omega
    have bound : i * pairCost H fee + pairCost H fee ≤ n * pairCost H fee := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ more
    refine .block (rootNode user code h.restart (by omega) counts more small roomy.1)
      fun t ⟨ht, t0, t3, t1, t7, t6, t8⟩ => ?_
    have ⟨own, same⟩ := h.keeps ht own (by decide)
    have bytes := (same 32 (by decide) (by decide)).trans bytes
    have ht := h.resume ht
    have frame := ht.locals.frame
    have grown := ht.locals.effect.grown
    have node := span.field (32 * i) 32 (by omega)
    have inner := frame.enter (d := depth) (top := 80) (Nat.le_refl _) (by dsimp only; decide)
    have owned := (own _ (List.mem_singleton_self _)).1
    have width : (word (32 * i)).toNat = 32 * i := Nat.mod_eq_of_lt (by omega)
    have wide : (merkleRootOfPath leafHash (proofNodes proof i)).length = 32 :=
      Script.Taproot.merkleRootOfPath_length_of_length _ leafSize
    refine (branchRun (tools.now frame) ht.run inner.rebase ht.locals.cached (by omega)
      (left := merkleRootOfPath leafHash (proofNodes proof i))
      (right := (proof.drop (32 * i)).take 32)
      ⟨?_, ?_, ?_, by rw [t0, t3]; exact bytes⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, node_length size more⟩ short
      (by have := grown.room; omega)).bind fun u ⟨back, hash, effect⟩ => ?_
    · rw [t3, wide]
      rfl
    · rw [t1, wide]
      decide
    · rw [t0, wide]
      exact (Source.owned owned).enter frame (Nat.le_refl _) (by dsimp only; decide)
    · rw [t6, node_length size more]
      rfl
    · rw [t8, node_length size more, BitVec.toNat_sub, width]
      omega
    · rw [t7, node_length size more]
      exact (Source.input frame (node.mono fun _ h => h.1) (node.mono fun _ h => h.2)).enter frame
        (Nat.le_refl _) (by dsimp only; decide)
    · rw [t7, t6]
      exact (frame.argument (len := 32) (node.mono fun _ h => h.2)).trans
        (node_bytes (by omega) more held)
    · exact wide
    have hu := ht.answer back effect (of_decide_eq_true rfl) (by decide) (by decide)
    have own : GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first u.mem [(o, 32)] := fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact ⟨owned.after effect.grown, (own _ one).2⟩
    refine Served.block (rootKeep user code hu (.tail _ (.tail _ (.head _))) own)
      fun w ⟨hw, w0, own, bytes⟩ => ?_
    refine Served.block (rootNext user code hw) fun x ⟨hx, x0, x2, x3, xm⟩ => ?_
    refine ih (hx.weaken ?_) ⟨x0.trans w0, x2, x3⟩ (by omega) (by rw [xm]; exact own) ?_ (by omega)
    · rw [Nat.succ_mul]
      omega
    rw [xm, bytes, merkleRoot_succ]
    exact hash

/-- The function returns the root of the tree that the proof describes. -/
theorem rootRun (tools : TreeTools p lib H I s.mem e fee most) (call : Calls root link S g s)
    (frame : GoFrame p H ⟨S, D, 56⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 8 ≤ e ∧ e + 344 ≤ D) (kind : UInt8.ofBitVec ((s.regs 0).truncate 8) = v)
    (path : SliceArg p H ⟨S, D, 56⟩ s.mem (s.regs 3) (s.regs 1) (s.regs 7) proof)
    (size : proof.length = 32 * n) (small : 32 * n < 2 ^ 63)
    (code : SliceArg p H ⟨S, D, 56⟩ s.mem (s.regs 6) (s.regs 8) (s.regs 9) script)
    (short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (room : rootCost H fee n ≤ H.room s.mem) :
    Served p lib (Rooted p H S g link
      (merkleRootOfPath (tapLeafHash v script) (proofNodes proof n)) (rootCost H fee n) s) s := by
  -- The proof and the script become inputs of the function.
  have pathSource := path.source
  have pathLen := path.size
  have pathRoom := path.room
  rw [size] at pathSource pathLen pathRoom
  obtain ⟨os, list⟩ : ∃ os, os = [(s.regs 3, 32 * n), (s.regs 6, script.length)] := ⟨_, rfl⟩
  have wide : GoFrame p H ⟨S, D, 56⟩ g (Among I os) s.mem s.mem :=
    frame.sources fun r mem => by
      simp only [list, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact pathSource
      exact code.source
  have wider : TreeTools p lib H (Among I os) s.mem e fee most := tools.widen frame
  have span := Among.span (I := I) (os := os) (r := (s.regs 3, 32 * n)) pathSource.1
    (by rw [list]; exact .head _)
  have data := Among.span (I := I) (os := os) (r := (s.regs 6, script.length)) code.source.1
    (by rw [list]; exact .tail _ (.head _))
  unfold rootCost at room ⊢
  have user := wider.base.user
  have text := wider.texts (root, btcdAMD64TapscriptRootHash) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨S, D, 56⟩ g (Among I os) s.mem s.mem
      [(0, 56)] [] 0 s.mem :=
    ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (rootEnter user text base (by omega) call rfl) fun t ⟨ht, t0⟩ => ?_
  refine ht.make wider.base.texts .hash (wider.base.types .hash) wider.base.makes (by omega)
    t0 (of_decide_eq_true rfl) (by change 0 + H.charge 32 ≤ _; omega)
    (fun t o t0 _ own _ _ _ ht => ?_) (by decide) (by decide)
  refine .block (rootLeaf user text ht.restart (by omega) t0) fun u ⟨hu, u0, u3, u1, u7⟩ => ?_
  have own := (ht.keeps (N := 32) hu own (by decide)).1
  have hu := ht.resume hu
  have inner := hu.locals.frame
  have grown := hu.locals.effect.grown
  have script_ : SliceArg p H ⟨S - word 120, D - 120, 64⟩ u.mem (u.regs 3) (u.regs 1) (u.regs 7)
      script := by
    rw [u3, u1, u7]
    exact ⟨code.size, code.room,
      (Source.input inner (data.mono fun _ h => h.1) (data.mono fun _ h => h.2)).enter inner
        (Nat.le_refl _) (by dsimp only; decide),
      (inner.argument (by rw [code.length]; exact data.mono fun _ h => h.2)).trans code.bytes⟩
  have charge : GoType.hash.size = 32 := rfl
  rw [charge] at hu grown
  refine (leafRun (v := v) (wider.now inner) hu.run (inner.enter (d := D - 120) (top := 64)
      (Nat.le_refl _) (by dsimp only; decide)).rebase hu.locals.cached (by omega) (by
      rw [u0, ← kind]
      refine congrArg UInt8.ofBitVec ?_
      generalize s.regs 0 = x
      bv_decide) script_ short.2 (by have := grown.room; omega)).bind
    fun w ⟨back, hash, effect⟩ => ?_
  have hw := hu.answer back effect (of_decide_eq_true rfl) (by decide) (by decide)
  have owned := (own _ (List.mem_singleton_self _)).1
  have own : GoLocals.Fresh p H ⟨S - word 120, D - 120, 176⟩ (Among I os) s.mem w.mem
      [(o, 32)] := fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨owned.after effect.grown, (own _ one).2⟩
  refine Served.block (rootStore user text hw (.head _) own) fun x ⟨hx, x0, own, bytes⟩ => ?_
  rw [pathLen] at hx
  refine Served.block (rootCount user text hx.restart small) fun y ⟨hy, y0, y2, y3⟩ => ?_
  have ⟨own, same⟩ := hx.keeps hy own (by decide)
  have hy := hx.resume hy
  have begin_ : ShaReply.argument y.mem o 32 =
      merkleRootOfPath (tapLeafHash v script) (proofNodes proof 0) :=
    (same 32 (by decide) (by decide)).trans (bytes.trans hash)
  refine (rootLoop (i := 0) (cost := H.charge 32 + leafCost H fee) wider (by omega)
    (hy.weaken (by omega)) ⟨y0.trans x0, y2, y3⟩ (Nat.zero_le _) small
    pathRoom own begin_ (Script.Taproot.tapLeafHash_length _ _) size span
    (by rw [← pathLen]; exact path.bytes) call.canonical short.1 (by omega)).bind
    fun z ⟨run, z0, z3, z1, own, bytes, locals⟩ => .done ?_
  have done := (own _ (List.mem_singleton_self _)).1
  have free := (own _ (List.mem_singleton_self _)).2
  rw [BitVec.sub_add_cancel] at run
  refine ⟨run, z3, z1, ?_, ?_, ?_, ?_, by rw [z0]; exact bytes, ?_⟩ <;> try rw [z0]
  · exact done.read
  · exact done.write
  · exact free
  · exact fun i hi => (done.safe.2 i hi).live
  have shut := closed (k := 120) (area := [(0, 56)])
    (locals.weaken (more := H.charge 32 + leafCost H fee + n * pairCost H fee) (by omega)) wide
    (by omega)
  simpa [GoLocals.parts, word] using shut.effect

end BtcLean.Impl.ISA.X86.Taproot
