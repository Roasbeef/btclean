import BtcLean.Impl.ISA.ControlFields
import BtcLean.Impl.ISA.RV64.ExecuteMemEqualAny
import BtcLean.Impl.ISA.RV64.LeafVerdict
import BtcLean.Impl.ISA.RV64.OutputKeyRun
import BtcLean.Impl.ISA.RV64.RootHashRun

/-!
  # The leaf commitment check of btcd on RV64

  This module joins the blocks of verifyTaprootLeafCommitmentFields with the
  proved Merkle root, the proved output key and the proved comparison of bytes.

  Checked claims:
  * The function returns a null error exactly if the internal key, tweaked by
    the root of the leaf and the path, is the witness program with the parity
    in the control block.
  * It changes only its spill slots, the unused stack and free heap memory.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Execute (SameBytes memEqualAny vectorFlag)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (merkleRootOfPath tapLeafHash tweakPubKey)

set_option maxRecDepth 32768

/-- The heap that the check takes at most. -/
def commitCost (H : GoHeap) (fee n : Nat) : Nat := rootCost H fee n + keyCost H fee + H.charge 24

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link err data odd a b : Word}
  {D depth e fee cost most n : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {l : Fields} {r w : Nat → Word} {post : State → Prop}

/-- A proved leaf function is a run to the state after its return. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Returns.arrives (h : Returns p s post) :
    CheckedArrives p s post := by
  obtain ⟨before, after, path, _, last, ok⟩ := h
  exact ⟨after, path.tail last, ok⟩

/-- Two ranges have the same bytes exactly if they hold the same list. -/
theorem same_argument (small : n < 2 ^ 64) :
    SameBytes m a b n ↔ ShaReply.argument m a (word n) = ShaReply.argument m b (word n) := by
  have width : (word n).toNat = n := Nat.mod_eq_of_lt small
  constructor
  · intro same
    unfold ShaReply.argument
    congr 1
    funext i
    exact congrArg UInt8.ofBitVec (same i.val (by have := i.isLt; omega))
  · intro eq j hj
    have at_ := congrFun (List.ofFn_injective eq) ⟨j, by omega⟩
    exact congrArg UInt8.toBitVec at_

/-- What the function owes at its end: the state of the caller, a verdict and
the changes. -/
abbrev Ends (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (cost : Nat) (good : Prop) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + 200 ∧ t.regs 27 = g ∧ (t.regs 10 = 0 ↔ good) ∧
    GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start first commitArea [] cost t.mem

/-- A branch that builds an error returns it. -/
theorem commitFail {k : Nat × Nat} {good : Prop} (tools : TreeTools p lib H I start e fee most)
    (deep : e ≤ depth) (h : InCommit p H sp g depth I start first (commit + word k.1) l cost s)
    (place : k ∈ errorPlaces) (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link)
    (room : cost + H.charge 24 ≤ H.room first) (bad : ¬good) :
    Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24) good) s := by
  have code := tools.texts (commit, btcdRV64VerifyTaprootLeafCommitment) (by simp [treeTexts])
  refine .block (commitError code h place at_) fun t ⟨ht, t1, t10, t11⟩ => ?_
  refine ht.convert (tools.texts _ (by simp [treeTexts])) (tools.texts _ (by simp [treeTexts]))
    (tools.constants _ (by simp [treeConstants])) tools.errors deep t1 ?_ t10 t11 (by decide)
    (by decide) (by decide) (of_decide_eq_true rfl) (by decide) room fun u hu => ?_
  · simp only [errorPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
    rcases place with rfl | rfl | rfl | rfl <;> decide
  refine .block (commitReject code hu place (.head _) even) fun v ⟨vpc, v2, v27, v10, vm⟩ =>
    .done ⟨vpc, v2, v27, ⟨fun z => absurd z v10, fun z => absurd z bad⟩, ?_⟩
  rw [vm]
  exact hu.locals.forget (List.forall_mem_nil _)

/-- If there is no output key, then the function returns an error. -/
theorem commitNone {good : Prop} (tools : TreeTools p lib H I start e fee most) (deep : e ≤ depth)
    (h : InCommit p H sp g depth I start first (commit + 212 + 72) (keyedFields link r err data odd)
      cost s) (one : s.regs 11 = err) (error : err ≠ 0) (even : link &&& ~~~1 = link)
    (room : cost + H.charge 24 ≤ H.room first) (bad : ¬good) :
    Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24) good) s := by
  have code := tools.texts (commit, btcdRV64VerifyTaprootLeafCommitment) (by simp [treeTexts])
  have range := tools.constants (btcdRV64ErrTweakRangeBase, btcdRV64ErrTweakRange)
    (by simp [treeConstants])
  have infinity := tools.constants (btcdRV64ErrTweakInfinityBase, btcdRV64ErrTweakInfinity)
    (by simp [treeConstants])
  have hop := hopErrors (tools.texts _ (by simp [treeTexts]))
  have equal := tools.texts (btcdRV64InterfaceEqualBase, btcdRV64InterfaceEqual)
    (by simp [treeTexts])
  have saved : ((0, 8, link) : Nat × Nat × Word) ∈ keyedFields link r err data odd := by simp
  -- The test for the second tweak error and the return of another error.
  have second (t : State) (ht : InCommit p H sp g depth I start first (commit + 330)
      (keyedFields link r err data odd) cost t) (t11 : t.regs 11 = err) :
      Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24) good) t := by
    have last (u : State) (hu : InCommit p H sp g depth I start first (commit + 376)
        (keyedFields link r err data odd) cost u) (u11 : u.regs 11 = err) :
        Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24) good) u := by
      refine .block (commitOther code hu (by rw [u11]; exact error) saved even)
        fun v ⟨vpc, v2, v27, v10, vm⟩ =>
          .done ⟨vpc, v2, v27, ⟨fun z => absurd z v10, fun z => absurd z bad⟩, ?_⟩
      rw [vm]
      exact (hu.locals.weaken (by omega)).forget (List.forall_mem_nil _)
    by_cases tag : t.regs 11 = errorTag
    · refine .block (infinityCall code infinity ht tag) fun u ⟨hu, u1, u10⟩ => ?_
      refine hu.hop hop fun v hv regs vm => ?_
      have v1 := (regs 1 (by decide)).trans u1
      refine (tools.calls.errors I start v (hv.enter equal v1 (by decide) deep (by decide))
        (range.now hv.locals.frame) ((regs 10 (by decide)).trans (u10.trans
          (error_tag range hv.locals.frame (.inl rfl)).1.2.symm))).run fun w ⟨back, _, effect⟩ => ?_
      have hw := hv.reply v1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
      refine .block (infinityReply code hw) fun x hx => ?_
      rcases hx with hx | ⟨hx, x11⟩
      · exact commitFail (k := (564, 600)) tools deep hx (by decide) saved even room bad
      exact last x hx x11
    refine .block (infinitySkip code infinity ht tag) fun u ⟨hu, _, same⟩ => ?_
    exact last u hu ((same 11 (by decide) (by decide)).trans t11)
  by_cases tag : s.regs 11 = errorTag
  · refine .block (rangeCall code range h tag) fun u ⟨hu, u1, u10⟩ => ?_
    refine hu.hop hop fun v hv regs vm => ?_
    have v1 := (regs 1 (by decide)).trans u1
    refine (tools.calls.errors I start v (hv.enter equal v1 (by decide) deep (by decide))
      (range.now hv.locals.frame) ((regs 10 (by decide)).trans (u10.trans
        (error_tag range hv.locals.frame (.inl rfl)).1.2.symm))).run fun w ⟨back, _, effect⟩ => ?_
    have hw := hv.reply v1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
    refine .block (rangeReply code hw) fun x hx => ?_
    rcases hx with hx | ⟨hx, x11⟩
    · exact commitFail (k := (620, 656)) tools deep hx (by decide) saved even room bad
    exact second x hx x11
  refine .block (rangeSkip code range h tag) fun u ⟨hu, _, same⟩ => ?_
  exact second u hu ((same 11 (by decide) (by decide)).trans one)

/-- With an output key the function compares the key and the parity. -/
theorem commitSome {program : List UInt8} (tools : TreeTools p lib H I start e fee most)
    (deep : e ≤ depth) (vector : Constant p I start (vectorFlag, #[0]))
    (h : InCommit p H sp g depth I start first (commit + 212 + 72) (readyFields link r w data odd)
      cost s) (fine : s.regs 11 = 0) (even : link &&& ~~~1 = link)
    (record : Span (fun x => p.readable x ∧ I x) (r 10) 56) (line : (r 10).toNat % 8 = 0)
    (input : Span (fun x => p.readable x ∧ I x) (r 11) program.length)
    (small : program.length < 2 ^ 63) (size : r 12 = word program.length)
    (bytes : ShaReply.argument start (r 11) (word program.length) = program)
    (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24)
      (ShaReply.argument s.mem (sp + word 95) 32 = program ∧
        readLE start (r 10 + word 24) 1 = odd)) s := by
  have code := tools.texts (commit, btcdRV64VerifyTaprootLeafCommitment) (by simp [treeTexts])
  have range := tools.constants (btcdRV64ErrTweakRangeBase, btcdRV64ErrTweakRange)
    (by simp [treeConstants])
  have infinity := tools.constants (btcdRV64ErrTweakInfinityBase, btcdRV64ErrTweakInfinity)
    (by simp [treeConstants])
  have equal := tools.texts (btcdRV64MemEqualBase, btcdRV64MemEqual) (by simp [treeTexts])
  refine .block (rangeSkip code range h (by rw [fine]; decide)) fun t ⟨ht, tm, tr⟩ => ?_
  have t11 := (tr 11 (by decide) (by decide)).trans fine
  refine .block (infinitySkip code infinity ht (by rw [t11]; decide)) fun u ⟨hu, um, ur⟩ => ?_
  have u11 := (ur 11 (by decide) (by decide)).trans t11
  have um := um.trans tm
  by_cases fits : r 12 = 32
  · have count : program.length = 32 := by
      have := congrArg BitVec.toNat (size.symm.trans fits)
      rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    rw [count] at input bytes
    refine .block (commitCompare code hu u11 (by simp) (by simp) fits)
      fun v ⟨hv, v1, v10, v11, v12, vm⟩ => ?_
    refine hv.hop (hopEqual (tools.texts _ (by simp [treeTexts]))) fun x hx regs xm => ?_
    have x1 := (regs 1 (by decide)).trans v1
    have frame := hx.locals.frame
    have flag := vector.now frame
    have compared := (memEqualAny (m := x.mem) (r := x.regs) (equal.now frame) equal.1
      (n := 32) (by decide) (frame.held.high frame.held.read (off := 95) (n := 32)
        (by dsimp only; decide))
      (input.mono fun _ h => h.1) (by simpa using vector.1.2 0 (by decide))
      (by simpa using flag 0 (by decide)) ((regs 10 (by decide)).trans v10)
      ((regs 11 (by decide)).trans v11) ((regs 12 (by decide)).trans v12)
      (by rw [x1]; decide)).arrives
    refine .block (from_pc hx.pc compared) fun y ⟨ypc, y2, y27, ym, bit, same⟩ => ?_
    have hy := hx.goto ⟨ypc.trans x1, y2.trans hx.stack, y27.trans hx.thread⟩ ym
    have key : y.regs 10 = 1 ↔ ShaReply.argument s.mem (sp + word 95) 32 = program := by
      rw [same, same_argument (by decide), ← um, ← vm, ← xm]
      rw [show ShaReply.argument x.mem (r 11) (word 32) = program from
        (frame.argument (len := 32) (input.mono fun _ h => h.2)).trans bytes]
      rfl
    by_cases yes : y.regs 10 = 1
    · refine .block (commitParity (odd := odd) code hy yes record line (by simp) (by simp)) fun z hz
        => ?_
      split at hz
      next parity =>
        refine .block (commitAccept code hz (by simp) even) fun v ⟨vpc, v2, v27, v10, vm⟩ =>
          .done ⟨vpc, v2, v27, ⟨fun _ => ⟨key.mp yes, parity⟩, fun _ => v10⟩, ?_⟩
        rw [vm]
        exact (hz.locals.weaken (by omega)).forget (List.forall_mem_nil _)
      next parity =>
        exact commitFail (k := (424, 460)) tools deep hz (by decide) (by simp) even room
          fun ok => parity ok.2
    refine .block (commitDiffer code hy (bit.resolve_right yes)) fun z hz => ?_
    exact commitFail (k := (494, 530)) tools deep hz (by decide) (by simp) even room
      fun ok => yes (key.mpr ok.1)
  refine .block (commitLength code hu u11 (by simp) fits) fun z hz => ?_
  refine commitFail (k := (494, 530)) tools deep hz (by decide) (by simp) even room
    fun ok => fits ?_
  rw [size, ← ok.1, ShaReply.argument, List.length_ofFn]
  rfl

/-- The function accepts exactly the leaves to which the program commits. -/
theorem commitRun {key proof program script : List UInt8} {parity : Bool} {v : UInt8}
    (tools : TreeTools p lib H I s.mem e fee most) (vector : Constant p I s.mem (vectorFlag, #[0]))
    (pc : s.pc = commit)
    (frame : GoFrame p H ⟨s.regs 2, D, 64⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 520 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (fields : ControlFields p H ⟨s.regs 2, D, 64⟩ s.mem (s.regs 10) key proof parity v)
    (target : SliceArg p H ⟨s.regs 2, D, 64⟩ s.mem (s.regs 11) (s.regs 12) (s.regs 13) program)
    (code : SliceArg p H ⟨s.regs 2, D, 64⟩ s.mem (s.regs 14) (s.regs 15) (s.regs 16) script)
    (width : key.length = 32) (size : proof.length = 32 * n) (small : 32 * n < 2 ^ 63)
    (tiny : program.length < 2 ^ 63)
    (short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (room : commitCost H fee n ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      (t.regs 10 = 0 ↔ tweakPubKey key (merkleRootOfPath (tapLeafHash v script)
        (proofNodes proof n)) = some (parity, program)) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 56)] (commitCost H fee n) s.mem t.mem)
      s := by
  -- The structure and the four slices become inputs of the function.
  obtain ⟨os, list⟩ : ∃ os, os = [(s.regs 10, 56), (readLE s.mem (s.regs 10) 8, key.length),
    (readLE s.mem (s.regs 10 + word 32) 8, proof.length), (s.regs 11, program.length),
    (s.regs 14, script.length)] := ⟨_, rfl⟩
  have wide : GoFrame p H ⟨s.regs 2, D, 64⟩ (s.regs 27) (Among I os) s.mem s.mem :=
    frame.sources fun r mem => by
      simp only [list, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      exacts [fields.source, fields.key.source, fields.proof.source, target.source, code.source]
  have tools : TreeTools p lib H (Among I os) s.mem e fee most := tools.widen frame
  have vector : Constant p (Among I os) s.mem (vectorFlag, #[0]) := vector.widen frame
  have data := Among.span (I := I) (os := os) fields.source.1 (by rw [list]; exact .head _)
  have keyData := Among.span (I := I) (os := os) fields.key.source.1
    (by rw [list]; exact .tail _ (.head _))
  have proofData := Among.span (I := I) (os := os) fields.proof.source.1
    (by rw [list]; exact .tail _ (.tail _ (.head _)))
  have targetData := Among.span (I := I) (os := os) target.source.1
    (by rw [list]; exact .tail _ (.tail _ (.tail _ (.head _))))
  have codeData := Among.span (I := I) (os := os) code.source.1
    (by rw [list]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  generalize Among I os = J at *
  dsimp only at data keyData proofData targetData codeData
  unfold commitCost at room ⊢
  have text := tools.texts (commit, btcdRV64VerifyTaprootLeafCommitment) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 64⟩ (s.regs 27) J s.mem s.mem [(8, 56)] [] 0
      s.mem := ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  -- The function computes the root.
  refine .block (commitEnter text base data fields.line (by omega) pc rfl rfl rfl)
    fun t ⟨ht, t1, t10, t11, t12, t13, tr⟩ => ?_
  have inner := ht.locals.frame
  have grown := ht.locals.effect.grown
  refine (rootRun (D := D - 200) (v := v) (n := n) (proof := proof) (script := script)
    (tools.now inner) ht.pc (by
      rw [ht.stack, ht.thread]
      exact (inner.enter (d := D - 200) (top := 64) (Nat.le_refl _) (by dsimp only; decide)).rebase)
    ht.locals.cached (by omega) (by rw [t1]; decide) (by
      rw [t10, ← fields.leaf]
      simp only [readLE, BitVec.add_zero]
      refine congrArg UInt8.ofBitVec ?_
      generalize s.mem _ = x
      bv_decide)
    (inputSlice inner proofData ht.stack (Nat.le_refl _) (by decide) t11
      (t12.trans fields.proof.size) (by rw [t13]; exact fields.proof.room)
      (by rw [← fields.proof.size]; exact fields.proof.bytes)) size small
    (inputSlice inner codeData ht.stack (Nat.le_refl _) (by decide) (tr 14 (by decide) (by decide))
      ((tr 15 (by decide) (by decide)).trans code.size)
      (by rw [tr 16 (by decide) (by decide)]; exact code.room)
      (by rw [← code.size]; exact code.bytes)) short (by have := grown.room; omega)).bind
    fun u ⟨back, u11, u12, read, write, free, live, root, effect⟩ => ?_
  have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  have fresh : GoOwned p H ⟨s.regs 2 - word 200, D - 200, 264⟩ J (u.regs 10) 32 u.mem :=
    .fresh inner read write free live
  -- The function tweaks the key.
  refine RV64.Served.block (commitKey text hu data fields.line)
    fun x ⟨hx, x1, xm, x10, x11, x12, x13, x14, x15⟩ => ?_
  have inner := hx.locals.frame
  have grown := hx.locals.effect.grown
  have rootSize : (merkleRootOfPath (tapLeafHash v script) (proofNodes proof n)).length = 32 :=
    Script.Taproot.merkleRootOfPath_length_of_length _ (Script.Taproot.tapLeafHash_length _ _)
  refine (keyRun (D := D - 200) (left := key)
    (right := merkleRootOfPath (tapLeafHash v script) (proofNodes proof n)) (tools.now inner) hx.pc
    (by
      rw [hx.stack, hx.thread]
      exact (inner.enter (d := D - 200) (top := 88) (Nat.le_refl _) (by dsimp only; decide)).rebase)
    hx.locals.cached (by omega) (by rw [x1]; decide)
    (inputSlice inner keyData hx.stack (Nat.le_refl _) (by decide) x10
      (x11.trans fields.key.size) (by rw [x12]; exact fields.key.room)
      (by rw [← fields.key.size]; exact fields.key.bytes))
    ⟨by rw [x14, u11, rootSize]; rfl, by rw [x15, u12, rootSize]; decide, ?_, ?_⟩
    ⟨width, rootSize⟩ (by rw [x10]; exact fields.some) short.1 (by have := grown.room; omega)).bind
    fun y ⟨back, reply, effect⟩ => ?_
  · rw [rootSize, x13, hx.stack, xm]
    exact (Source.owned fresh).enter (xm ▸ inner) (Nat.le_refl _) (by dsimp only; decide)
  · rw [x13, x14, u11, xm]
    exact root
  have hy := hx.reply x1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  rw [hx.stack] at reply
  -- The function saves the answer and moves the key.
  refine RV64.Served.block (commitSave text hy) fun z ⟨hz, z8, z7, z6, z11, z12, zk⟩ => ?_
  refine RV64.Served.block (hz.moved (text.part 130 (by decide) (by decide) (by decide +kernel))
    ByteLoop.roundLocal z8 z7 z6 (.inr (by decide)) (by decide) (of_decide_eq_true rfl)
    (by decide) (by decide)) fun t ⟨ht, one, tr⟩ => ?_
  refine RV64.Served.block (commitMove text ht) fun u ⟨hu, u8, u7, u6, um, ur⟩ => ?_
  have hu := hu.forget (l' := keyedFields (s.regs 1) s.regs (y.regs 11) (y.regs 12)
    (y.regs 10 &&& 0xff)) fun q mem => List.mem_append_right _ mem
  refine RV64.Served.block (hu.moved (text.part 212 (by decide) (by decide) (by decide +kernel))
    ByteLoop.roundLocal u8 u7 u6 (.inl (by decide)) (by decide) (of_decide_eq_true rfl)
    (by decide) (by decide)) fun x ⟨hx, two, xr⟩ => ?_
  have x11 : x.regs 11 = y.regs 11 := (xr 11 (by decide) (by decide) (by decide)).trans
    ((ur 11 (by decide) (by decide)).trans ((tr 11 (by decide) (by decide) (by decide)).trans z11))
  have moved : ShaReply.argument x.mem (s.regs 2 - word 200 + word 95) 32 =
      ShaReply.argument y.mem (s.regs 2 - word 200 + word 8) 32 := by
    rw [two, um, one, zk]
  have finish {good : Prop} {t : State} (same : good ↔ tweakPubKey key (merkleRootOfPath
      (tapLeafHash v script) (proofNodes proof n)) = some (parity, program))
      (ends : Ends p H (s.regs 2 - word 200) (s.regs 27) (s.regs 1) (D - 200) J s.mem s.mem
        (0 + rootCost H fee n + keyCost H fee + H.charge 24) good t) :
      Back s t ∧ (t.regs 10 = 0 ↔ tweakPubKey key (merkleRootOfPath (tapLeafHash v script)
        (proofNodes proof n)) = some (parity, program)) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 56)]
        (rootCost H fee n + keyCost H fee + H.charge 24) s.mem t.mem := by
    obtain ⟨tpc, t2, t27, t10, locals⟩ := ends
    exact ⟨⟨tpc, t2.trans (BitVec.sub_add_cancel _ _), t27⟩, t10.trans same,
      ((locals.weaken (by omega)).higher (k := 200) (a := ⟨s.regs 2, D, 64⟩) (area := [(8, 56)])
        (l := []) wide (by dsimp only; omega)).effect⟩
  cases result : tweakPubKey key (merkleRootOfPath (tapLeafHash v script) (proofNodes proof n)) with
  | none =>
    rw [← result]
    exact (commitNone (good := False) tools (by omega)
      (hx.forget fun q mem => List.mem_append_right _ mem) x11 (reply.1 result) even (by omega)
      id).bind fun t ends => .done (finish (by simp [result]) ends)
  | some out =>
    obtain ⟨odd, out⟩ := out
    obtain ⟨y11, y10, got⟩ := reply.2 odd out result
    rw [← result]
    rw [y11] at hx
    refine (commitSome (r := s.regs) tools (by omega) vector hx (x11.trans y11) even data
      fields.line
      targetData tiny target.size (by rw [← target.size]; exact target.bytes) (by omega)).bind
      fun t ends => .done (finish ?_ ends)
    rw [moved, got, y10, result]
    simp only [readLE, BitVec.add_zero, fields.parity, Option.some.injEq, Prod.mk.injEq]
    cases parity <;> cases odd <;> simp

end BtcLean.Impl.ISA.RV64.Taproot
