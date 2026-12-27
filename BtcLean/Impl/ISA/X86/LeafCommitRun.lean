import BtcLean.Impl.ISA.ControlFields
import BtcLean.Impl.ISA.X86.LeafVerdict
import BtcLean.Impl.ISA.X86.OutputKeyRun
import BtcLean.Impl.ISA.X86.RootHashRun

/-!
  # The leaf commitment check of btcd on x86-64

  This module joins the blocks of verifyTaprootLeafCommitmentFields with the
  proved Merkle root, the proved output key and the comparison of bytes.

  Checked claims:
  * The function returns a null error exactly if the internal key, tweaked by
    the root of the leaf and the path, is the witness program with the parity
    in the control block.
  * It changes only its spill slots, the unused stack and free heap memory.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (merkleRootOfPath tapLeafHash tweakPubKey)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link err data odd a : Word}
  {D depth e fee cost most n : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {l : Fields} {r w : Nat → Word} {bytes : List UInt8}

/-- The bytes of a range are stored there. -/
theorem stored_argument (small : bytes.length < 2 ^ 64)
    (same : ShaReply.argument m a (word bytes.length) = bytes) : Stored a bytes m := by
  intro i hi
  have width : (word bytes.length).toNat = bytes.length := Nat.mod_eq_of_lt small
  have at_ : (ShaReply.argument m a (word bytes.length))[i]'(by rw [same]; exact hi) = bytes[i] :=
    by simp only [same]
  rw [← at_]
  simp [ShaReply.argument]

/-- The low byte of a word has no other bits. -/
theorem byte_low (x : Word) : (x &&& 0xff) &&& 0xff = x &&& 0xff := by bv_decide

/-- What the function owes at its end: the state of the caller, a verdict and
the changes. -/
abbrev Ends (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (cost : Nat) (good : Prop) (t : State) : Prop :=
  Runs link (sp + word 208) g t ∧ (t.regs 0 = 0 ↔ good) ∧
    GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start first commitArea [] cost t.mem

/-- A branch that builds an error returns it. -/
theorem commitFail {k : Nat × Nat} {good : Prop} (tools : TreeTools p lib H I start e fee most)
    (deep : 8 + e ≤ depth)
    (h : InCommit p H sp g depth I start first (Runs (commit + word k.1) sp g) l cost s)
    (place : k ∈ errorPlaces) (at_ : (200, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47)
    (room : cost + H.charge 24 ≤ H.room first) (bad : ¬good) :
    Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24) good) s := by
  have user := tools.base.user
  have code := tools.texts (commit, btcdAMD64VerifyTaprootLeafCommitment) (by simp [treeTexts])
  refine .block (commitError user code h (by omega) place at_) fun t ⟨ht, t0, t3⟩ => ?_
  refine ht.convert (tools.texts _ (by simp [treeTexts])) (tools.constants _
    (by simp [treeConstants])) tools.errors deep t0 t3 (by decide) (by decide)
    (of_decide_eq_true rfl) (by decide) room fun u hu => ?_
  refine .block (commitReject user code hu place (.head _) canonical) fun v ⟨run, v0, vm⟩ =>
    .done ⟨run, ⟨fun z => absurd z v0, fun z => absurd z bad⟩, ?_⟩
  rw [vm]
  exact hu.locals.forget (List.forall_mem_nil _)

/-- If there is no output key, then the function returns an error. -/
theorem commitNone {good : Prop} (tools : TreeTools p lib H I start e fee most)
    (deep : 8 + e ≤ depth)
    (h : InCommit p H sp g depth I start first (Runs (commit + 192) sp g)
      (keyedFields link r err data odd) cost s) (one : s.regs 3 = err) (error : err ≠ 0)
    (canonical : link.toNat < 2 ^ 47) (room : cost + H.charge 24 ≤ H.room first) (bad : ¬good) :
    Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24) good) s := by
  have user := tools.base.user
  have code := tools.texts (commit, btcdAMD64VerifyTaprootLeafCommitment) (by simp [treeTexts])
  have range := tools.constants (btcdAMD64ErrTweakRangeBase, btcdAMD64ErrTweakRange)
    (by simp [treeConstants])
  have infinity := tools.constants (btcdAMD64ErrTweakInfinityBase, btcdAMD64ErrTweakInfinity)
    (by simp [treeConstants])
  have equal := tools.texts (btcdAMD64InterfaceEqualBase, btcdAMD64InterfaceEqual)
    (by simp [treeTexts])
  have table := tools.constants (btcdAMD64ErrorStringITabBase, btcdAMD64ErrorStringITab)
    (by simp [treeConstants])
  have type := tools.constants (btcdAMD64ErrorStringPointerTypeBase,
    btcdAMD64ErrorStringPointerType) (by simp [treeConstants])
  have push : 8 ≤ depth := by omega
  have saved : ((200, 8, link) : Nat × Nat × Word) ∈ keyedFields link r err data odd := by simp
  -- The test for the second tweak error and the return of another error.
  have second (t : State) (ht : InCommit p H sp g depth I start first (Runs (commit + 261) sp g)
      (keyedFields link r err data odd) cost t) (t3 : t.regs 3 = err) :
      Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24) good) t := by
    have last (u : State) (hu : InCommit p H sp g depth I start first (Runs (commit + 330) sp g)
        (keyedFields link r err data odd) cost u) (u3 : u.regs 3 = err) :
        Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24) good) u := by
      refine .block (commitOther user code hu (by rw [u3]; exact error) saved canonical)
        fun v ⟨run, v0, vm⟩ =>
          .done ⟨run, ⟨fun z => absurd z v0, fun z => absurd z bad⟩, ?_⟩
      rw [vm]
      exact (hu.locals.weaken (by omega)).forget (List.forall_mem_nil _)
    by_cases tag : t.regs 3 = errorTag
    · refine .block (infinityCall user code infinity ht push tag) fun v ⟨hv, v0⟩ => ?_
      refine .block (InterfaceEqual.equal_run
        (hv.run.enter hv.locals.frame equal deep (by decide)) equal user tools.deep table type v0)
        fun w ⟨back, _, effect⟩ => ?_
      have hw := hv.reply (n := 24) push back effect (of_decide_eq_true rfl) (by decide)
        (by decide)
      refine .block (infinityReply user code hw) fun x hx => ?_
      rcases hx with hx | ⟨hx, x3⟩
      · exact commitFail (k := (593, 652)) tools deep hx (by decide) saved canonical room bad
      exact last x hx x3
    refine .block (infinitySkip user code infinity ht tag) fun u ⟨hu, _, same, _⟩ => ?_
    exact last u hu (same.trans t3)
  by_cases tag : s.regs 3 = errorTag
  · refine .block (rangeCall user code range h push tag) fun v ⟨hv, v0⟩ => ?_
    refine .block (InterfaceEqual.equal_run
      (hv.run.enter hv.locals.frame equal deep (by decide)) equal user tools.deep table type v0)
      fun w ⟨back, _, effect⟩ => ?_
    have hw := hv.reply (n := 24) push back effect (of_decide_eq_true rfl) (by decide)
      (by decide)
    refine .block (rangeReply user code hw) fun x hx => ?_
    rcases hx with hx | ⟨hx, x3⟩
    · exact commitFail (k := (671, 730)) tools deep hx (by decide) saved canonical room bad
    exact second x hx x3
  refine .block (rangeSkip user code range h tag) fun u ⟨hu, _, same, _⟩ => ?_
  exact second u hu (same.trans one)

/-- With an output key the function compares the key and the parity. -/
theorem commitSome {program : List UInt8} (tools : TreeTools p lib H I start e fee most)
    (deep : 8 + e ≤ depth)
    (h : InCommit p H sp g depth I start first (Runs (commit + 192) sp g)
      (readyFields link r w 0 data odd) cost s) (fine : s.regs 3 = 0)
    (place : s.regs 11 = sp + word 87) (canonical : link.toNat < 2 ^ 47)
    (byte : odd &&& 0xff = odd) (record : Span (fun x => p.readable x ∧ I x) (r 0) 56)
    (input : Span (fun x => p.readable x ∧ I x) (r 3) program.length)
    (small : program.length < 2 ^ 63) (size : r 1 = word program.length)
    (bytes : ShaReply.argument start (r 3) (word program.length) = program)
    (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (Ends p H sp g link depth I start first (cost + H.charge 24)
      (ShaReply.argument s.mem (sp + word 87) 32 = program ∧
        readLE start (r 0 + word 24) 1 = odd)) s := by
  have user := tools.base.user
  have code := tools.texts (commit, btcdAMD64VerifyTaprootLeafCommitment) (by simp [treeTexts])
  have range := tools.constants (btcdAMD64ErrTweakRangeBase, btcdAMD64ErrTweakRange)
    (by simp [treeConstants])
  have infinity := tools.constants (btcdAMD64ErrTweakInfinityBase, btcdAMD64ErrTweakInfinity)
    (by simp [treeConstants])
  refine .block (rangeSkip user code range h (by rw [fine]; decide)) fun t ⟨ht, tm, t3, t11⟩ => ?_
  refine .block (infinitySkip user code infinity ht (by rw [t3, fine]; decide))
    fun u ⟨hu, um, u3, u11⟩ => ?_
  have um := um.trans tm
  have u3 := u3.trans (t3.trans fine)
  have u11 := u11.trans (t11.trans place)
  by_cases fits : r 1 = 32
  · have count : program.length = 32 := by
      have := congrArg BitVec.toNat (size.symm.trans fits)
      rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    refine .block (commitCompare user code hu (by omega) u3 (by simp) (by simp) fits)
      fun v ⟨hv, v0, v3, v1⟩ => ?_
    have frame := hv.locals.frame
    have key : ShaReply.argument v.mem (sp + word 87) 32 =
        ShaReply.argument s.mem (sp + word 87) 32 := by
      have all {m : Memory} {l' : Fields} {c : Nat}
          (h : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start first commitArea
            (readyFields link r w 0 data odd) c m) (i : Nat) (hi : i < 4) :
          words m (sp + word 87) i = w i :=
        quad_words (o := 87) (w := w) (fun f mem => h.holds f (List.mem_append_left _ mem)) i hi
      exact argument_words fun i hi => (all (l' := []) hv.locals i hi).trans
        (all (l' := []) h.locals i hi).symm
    obtain ⟨found, found_⟩ : ∃ q, q = ShaReply.argument s.mem (sp + word 87) 32 := ⟨_, rfl⟩
    have width : found.length = 32 := by
      rw [found_, ShaReply.argument, List.length_ofFn]
      rfl
    have area : Span p.readable (sp + word 87) 32 :=
      frame.held.high (off := 87) (n := 32) frame.held.read (by dsimp only; decide)
    refine (tools.compares I start v found program (hv.run.enter frame
      (tools.texts (_, btcdAMD64MemEqual) (by simp [treeTexts])) (by omega) (by decide))
      (tools.texts (_, btcdAMD64MemEqualBody) (by simp [treeTexts]))
      (by rw [v1, width]; rfl) (count.trans width.symm)
      (by rw [v0, u11, width]; exact area)
      (by rw [v3]; exact input.mono fun _ h => h.1)
      (by
        rw [v0, u11]
        refine stored_argument (by omega) ?_
        rw [width]
        exact key.trans found_.symm)
      (by
        rw [v3]
        refine stored_argument (by omega) ((frame.argument ?_).trans bytes)
        rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact input.mono fun _ h => h.2)).run fun y ⟨back, ym, bit⟩ => ?_
    have hy : InCommit p H sp g depth I start first (Runs (commit + 383) sp g)
        (readyFields link r w 0 data odd) cost y := ⟨hv.run.back back, by rw [ym]; exact hv.locals⟩
    rw [← found_]
    by_cases yes : found = program
    · rw [ite_eq_left yes] at bit
      refine .block (commitParity (odd := odd) user code hy bit record (by simp) (by simp) byte)
        fun z hz => ?_
      split at hz
      next parity =>
        refine .block (commitAccept user code hz (by simp) canonical) fun v ⟨run, v0, vm⟩ =>
          .done ⟨run, ⟨fun _ => ⟨yes, parity⟩, fun _ => v0⟩, ?_⟩
        rw [vm]
        exact (hz.locals.weaken (by omega)).forget (List.forall_mem_nil _)
      next parity =>
        exact commitFail (k := (406, 465)) tools deep hz (by decide) (by simp) canonical room
          fun ok => parity ok.2
    rw [ite_eq_right yes] at bit
    refine .block (commitDiffer code hy bit) fun z hz => ?_
    exact commitFail (k := (500, 559)) tools deep hz (by decide) (by simp) canonical room
      fun ok => yes ok.1
  refine .block (commitLength user code hu u3 (by simp) fits) fun z hz => ?_
  refine commitFail (k := (500, 559)) tools deep hz (by decide) (by simp) canonical room
    fun ok => fits ?_
  rw [size, ← ok.1, ShaReply.argument, List.length_ofFn]
  rfl

/-- The function accepts exactly the leaves to which the program commits. -/
theorem commitRun {key proof program script : List UInt8} {parity : Bool} {v : UInt8}
    (tools : TreeTools p lib H I s.mem e fee most) (call : Calls commit link S g s)
    (frame : GoFrame p H ⟨S, D, 56⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 552 ≤ D)
    (fields : ControlFields p H ⟨S, D, 56⟩ s.mem (s.regs 0) key proof parity v)
    (target : SliceArg p H ⟨S, D, 56⟩ s.mem (s.regs 3) (s.regs 1) (s.regs 7) program)
    (code : SliceArg p H ⟨S, D, 56⟩ s.mem (s.regs 6) (s.regs 8) (s.regs 9) script)
    (width : key.length = 32) (size : proof.length = 32 * n) (small : 32 * n < 2 ^ 63)
    (tiny : program.length < 2 ^ 63)
    (short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (room : commitCost H fee n ≤ H.room s.mem) :
    Served p lib (fun t => Runs link S g t ∧
      (t.regs 0 = 0 ↔ tweakPubKey key (merkleRootOfPath (tapLeafHash v script)
        (proofNodes proof n)) = some (parity, program)) ∧
      GoEffect p writerAssert H S [(S, 56)] (commitCost H fee n) s.mem t.mem) s := by
  -- The structure and the four slices become inputs of the function.
  obtain ⟨os, list⟩ : ∃ os, os = [(s.regs 0, 56), (readLE s.mem (s.regs 0) 8, key.length),
    (readLE s.mem (s.regs 0 + word 32) 8, proof.length), (s.regs 3, program.length),
    (s.regs 6, script.length)] := ⟨_, rfl⟩
  have wide : GoFrame p H ⟨S, D, 56⟩ g (Among I os) s.mem s.mem :=
    frame.sources fun r mem => by
      simp only [list, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      exacts [fields.source, fields.key.source, fields.proof.source, target.source, code.source]
  have tools : TreeTools p lib H (Among I os) s.mem e fee most := tools.widen frame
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
  have user := tools.base.user
  have text := tools.texts (commit, btcdAMD64VerifyTaprootLeafCommitment) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨S, D, 56⟩ g J s.mem s.mem [(0, 56)] [] 0 s.mem :=
    ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  -- The function computes the root.
  refine .block (commitEnter user text base data (by omega) call)
    fun t ⟨ht, t0, t3, t1, t7, t6, t8, t9⟩ => ?_
  have inner := ht.locals.frame
  have grown := ht.locals.effect.grown
  refine (rootRun (D := D - 208) (v := v) (n := n) (proof := proof) (script := script)
    (tools.now inner) ht.run
    (inner.enter (d := D - 208) (top := 56) (Nat.le_refl _) (by dsimp only; decide)).rebase
    ht.locals.cached (by omega) (by
      rw [t0, ← fields.leaf]
      simp only [readLE, BitVec.add_zero]
      refine congrArg UInt8.ofBitVec ?_
      generalize s.mem _ = x
      bv_decide)
    (inputSlice inner proofData (Nat.le_refl _) (by decide) t3
      (t1.trans fields.proof.size) (by rw [t7]; exact fields.proof.room)
      (by rw [← fields.proof.size]; exact fields.proof.bytes)) size small
    (inputSlice inner codeData (Nat.le_refl _) (by decide) t6 (t8.trans code.size)
      (by rw [t9]; exact code.room) (by rw [← code.size]; exact code.bytes)) short
    (by have := grown.room; omega)).bind
    fun u ⟨back, u3, u1, read, write, free, live, root, effect⟩ => ?_
  have hu := ht.answer back effect (of_decide_eq_true rfl) (by decide) (by decide)
  have own : GoLocals.Fresh p H ⟨S - word 208, D - 208, 264⟩ J s.mem u.mem [(u.regs 0, 32)] :=
    fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact ⟨.fresh inner read write free live, fun i hi was => free i hi (grown.live _ was)⟩
  -- The function tweaks the key.
  refine Served.block (commitKey user text hu.restart (by omega) data)
    fun x ⟨hx, x0, x3, x1, x7, x6, x8⟩ => ?_
  have ⟨own, same⟩ := hu.keeps hx own (by decide)
  have hx := hu.resume hx
  have inner := hx.locals.frame
  have grown := hx.locals.effect.grown
  have rootSize : (merkleRootOfPath (tapLeafHash v script) (proofNodes proof n)).length = 32 :=
    Script.Taproot.merkleRootOfPath_length_of_length _ (Script.Taproot.tapLeafHash_length _ _)
  refine (keyRun (D := D - 208) (left := key)
    (right := merkleRootOfPath (tapLeafHash v script) (proofNodes proof n)) (tools.now inner) hx.run
    (inner.enter (d := D - 208) (top := 80) (Nat.le_refl _) (by dsimp only; decide)).rebase
    hx.locals.cached (by omega)
    (inputSlice inner keyData (Nat.le_refl _) (by decide) x0
      (x3.trans fields.key.size) (by rw [x1]; exact fields.key.room)
      (by rw [← fields.key.size]; exact fields.key.bytes))
    ⟨by rw [x6, u3, rootSize]; rfl, by rw [x8, u1, rootSize]; decide, ?_, ?_⟩
    ⟨width, rootSize⟩ (by rw [x0]; exact fields.some) short.1 (by have := grown.room; omega)).bind
    fun y ⟨back, reply, effect⟩ => ?_
  · rw [rootSize, x7]
    exact (Source.owned (own _ (List.mem_singleton_self _)).1).enter inner (Nat.le_refl _)
      (by dsimp only; decide)
  · rw [x7, x6, u3]
    exact (same 32 (by decide) (by decide)).trans root
  have hy := hx.answer back effect (of_decide_eq_true rfl) (by decide) (by decide)
  -- The function saves the answer and moves the key.
  refine Served.block (commitSave user text hy) fun z ⟨hz, z3, z11⟩ => ?_
  have moved : ShaReply.argument z.mem (S - word 208 + word 87) 32 =
      ShaReply.argument y.mem (S - word 208 + word 0) 32 :=
    argument_words (quad_words (o := 87) (w := words y.mem (S - word 208 + word 0))
      fun f mem => hz.locals.holds f (List.mem_append_left _ mem))
  have finish {good : Prop} {t : State} (same : good ↔ tweakPubKey key (merkleRootOfPath
      (tapLeafHash v script) (proofNodes proof n)) = some (parity, program))
      (ends : Ends p H (S - word 208) g link (D - 208) J s.mem s.mem
        (0 + rootCost H fee n + keyCost H fee + H.charge 24) good t) :
      Runs link S g t ∧ (t.regs 0 = 0 ↔ tweakPubKey key (merkleRootOfPath (tapLeafHash v script)
        (proofNodes proof n)) = some (parity, program)) ∧
      GoEffect p writerAssert H S [(S, 56)] (rootCost H fee n + keyCost H fee + H.charge 24)
        s.mem t.mem := by
    obtain ⟨run, t0, locals⟩ := ends
    rw [BitVec.sub_add_cancel] at run
    refine ⟨run, t0.trans same, ?_⟩
    have done := closed (k := 208) (area := [(0, 56)])
      (locals.weaken (more := rootCost H fee n + keyCost H fee + H.charge 24) (by omega)) wide
      (by omega)
    simpa [GoLocals.parts, word] using done.effect
  cases result : tweakPubKey key (merkleRootOfPath (tapLeafHash v script) (proofNodes proof n)) with
  | none =>
    rw [← result]
    exact (commitNone (good := False) tools (by omega)
      (hz.forget fun q mem => List.mem_append_right _ mem) z3 (reply.1 result) call.canonical
      (by omega) id).bind fun t ends => .done (finish (by simp [result]) ends)
  | some out =>
    obtain ⟨odd, out⟩ := out
    obtain ⟨y3, y0, got⟩ := reply.2 odd out result
    rw [← result]
    rw [y3] at hz
    refine (commitSome (r := s.regs) tools (by omega) hz (z3.trans y3) z11 call.canonical
      (byte_low _) data targetData tiny target.size (by rw [← target.size]; exact target.bytes)
      (by omega)).bind fun t ends => .done (finish ?_ ends)
    rw [moved, got, y0, result]
    simp only [readLE, BitVec.add_zero, fields.parity, Option.some.injEq, Prod.mk.injEq]
    cases parity <;> cases odd <;> simp

end BtcLean.Impl.ISA.X86.Taproot
