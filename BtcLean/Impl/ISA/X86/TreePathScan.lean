import BtcLean.Impl.ISA.X86.LeafTools
import BtcLean.Impl.ISA.X86.TreePathMark
import BtcLean.Impl.ISA.X86.TreePathRun

/-!
  # A Taproot script path that ends before its script runs on btcd x86-64

  After a valid commitment verifyWitnessProgram looks at the leaf version, and
  for a tapscript at its opcodes.

  Checked claims:
  * For a leaf version other than 0xc0, and for a tapscript with an OP_SUCCESS
    opcode by the independent scan, every run marks the Taproot data and returns
    nil.
  * For every other tapscript every run reaches the execution part.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Scan (found)
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify verifyArea InVerify)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm o link data room wit cap : Word}
  {depth d cost fee k : Nat} {I : Word → Prop} {start first m : Memory} {s t : State}
  {post : State → Prop} {l : Fields} {script : List UInt8}

/-- The function has marked the Taproot data and has returned nil. -/
def Marks (p : Permissions) (H : GoHeap) (sp g link o : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (cost : Nat) (t : State) : Prop :=
  Runs link (sp + 392) g t ∧ t.regs 0 = 0 ∧
    ∃ m, GoLocals writerAssert p H ⟨sp, depth, 424⟩ g I start start verifyArea [] cost m ∧
      t.mem = storeLE 1 m (o + 64) 1

/-- A larger cost is also a bound. -/
theorem Marks.weaken {more : Nat} (h : Marks p H sp g link o depth I start cost t)
    (le : cost ≤ more) : Marks p H sp g link o depth I start more t := by
  obtain ⟨run, nil, m, locals, mem⟩ := h
  exact ⟨run, nil, m, locals.weaken le, mem⟩

/-- The function marks the Taproot data. -/
theorem marks (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start start (Runs (verify + word k) sp g) l cost s)
    (place : k ∈ markPlaces) (engine : s.regs 1 = vm) (at_ : (384, 8, link) ∈ l)
    (canonical : link.toNat < 2 ^ 47)
    (read : Span (fun x => p.readable x ∧ I x) vm 440) (new : Span p.writable o 72)
    (apart : DisjointRead o 72 sp 424 ∧
      DisjointRead o 72 verify btcdAMD64VerifyWitnessProgram.size)
    (held : readLE start (vm + 424) 8 = o) :
    CheckedArrives p s (Marks p H sp g link o depth I start cost) := by
  have f := h.locals.frame
  have run := h.run
  refine arrives_mono (from_pc run.pc (markRun (code.now f) code.1 place apart.2
    (user.read (f.held.base f.held.read)) (user.read (read.mono fun _ h => h.1)) (user.write new)
    apart.1 run.stack engine
    ((f.read ((read.field 424 8 (by decide)).mono fun _ h => h.2)).trans held) (h.know _ at_)
    canonical)) fun t ⟨pc, t4, t14, t46, t47, t0, mem⟩ => ?_
  exact ⟨⟨pc, t4, t14.trans run.thread, t46.trans run.low, t47.trans run.high⟩, t0, s.mem,
    h.locals.forget (List.forall_mem_nil _), mem⟩

/-- The known words of the frame after a call that changes the two argument
slots. -/
theorem leafed_avoid {len : Word} :
    Avoid (leafed data len room k (entered link vm wit cap)) [(0, 16)] 424 := by
  simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide

/-- The function looks at the leaf version and at the opcodes of a tapscript. -/
theorem leafRuns {version : UInt8}
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (tools : LeafTools p lib H d fee I start)
    (h : InVerify p H sp g depth I start start (Runs (verify + 3082) sp g)
      (leafed data (word script.length) room k (entered link vm wit cap)) cost s)
    (fine : s.regs 0 = 0) (kind : UInt8.ofBitVec (s.mem (sp + 265)) = version)
    (deep : 240 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (bytes : Span (fun x => p.readable x ∧ I x) data script.length)
    (contents : Stored data script start) (size : script.length < 2 ^ 31)
    (fits : script.length ≤ room.toNat) (small : room.toNat < 2 ^ 63)
    (read : Span (fun x => p.readable x ∧ I x) vm 440)
    (flags : readLE start vm 4 &&& 0x60000 = 0) (new : Span p.writable o 72)
    (apart : DisjointRead o 72 sp 424 ∧
      DisjointRead o 72 verify btcdAMD64VerifyWitnessProgram.size)
    (held : readLE start (vm + 424) 8 = o) (rich : cost + fee ≤ H.room start)
    (marked : ∀ t, version ≠ 0xc0 ∨ found script = true →
      Marks p H sp g link o depth I start (cost + fee) t → Served p lib post t)
    (plain : ∀ t, version = 0xc0 → found script = false →
      InVerify p H sp g depth I start start (Runs (verify + 3386) sp g)
        (leafed data (word script.length) room k (entered link vm wit cap)) (cost + fee) t →
      Served p lib post t) :
    Served p lib post s := by
  have user := tools.user
  have flag1 : readLE start vm 4 &&& 0x20000 = 0 := by
    generalize readLE start vm 4 = x at flags ⊢
    bv_decide
  have flag2 : readLE start vm 4 &&& 0x40000 = 0 := by
    generalize readLE start vm 4 = x at flags ⊢
    bv_decide
  have engine : Span (fun x => p.readable x ∧ I x) vm 4 := by
    have h := read.field 0 4 (by decide)
    rwa [show vm + BitVec.ofNat 64 0 = vm from BitVec.add_zero _] at h
  have byte : readLE s.mem (sp + 265) 1 = version.toBitVec.zeroExtend 64 := by
    rw [← kind]
    simp [readLE]
  by_cases tap : version = 0xc0
  swap
  · refine .block (leafUnknown (vm := vm) user code h fine (fun eq => tap ?_) (by simp) engine)
      fun t ⟨ht, _, t1⟩ => ?_
    · rw [byte] at eq
      have := congrArg (BitVec.setWidth 8) eq
      refine UInt8.eq_of_toBitVec_eq ?_
      simpa using this
    rw [ite_eq_left flag1] at ht
    exact .block (marks (k := 3362) (link := link) user code ht (by decide) t1 (by simp) canonical
      read new apart held) fun u done => marked u (.inl tap) (done.weaken (Nat.le_add_right _ _))
  subst tap
  refine .block (leafScan (data := data) (len := word script.length) (room := room) user code h
    fine (by rw [byte]; decide) (by simp) (by simp) (by simp) (by omega))
    fun t ⟨ht, at_, t0, t3, t1⟩ => ?_
  have f := h.locals.frame
  have inner : 8 + (232 + d) ≤ depth := by omega
  have source : Source p H ⟨sp, depth, 424⟩ s.mem data script.length :=
    .input f (bytes.mono fun _ h => h.1) (bytes.mono fun _ h => h.2)
  have enter := at_.enter f tools.scan inner (slots := 24) (by decide) (by decide)
  have stored : Stored (t.regs 0) script t.mem := fun i lt => by
    rw [t0]
    exact (enter.frame.same _ (bytes.2 i lt).2).trans (contents i lt)
  have left := (at_.room f (by omega)).trans' (by
    have := h.locals.effect.grown.room
    omega : fee ≤ H.room s.mem)
  refine (scan_run tools.errors enter tools.next tools.scan user tools.tables le_rfl t3 size
    (by rw [t1]; exact ⟨fits, small⟩)
    (by rw [t0]; exact at_.source f inner (by decide) source) stored tools.pay left).bind
    fun u ⟨back, verdict, effect⟩ => ?_
  have effect' := at_.effect f (by omega) effect (qs := [(sp, 16)]) fun r mem => .inr
    ⟨_, .head _, by
      obtain rfl := List.mem_singleton.mp mem
      rw [at_.up]
      exact .refl _⟩
  have hu := h.answer (at_.back back) effect' leafed_avoid (by decide) (by decide)
  by_cases hit : found script = true
  · rw [ite_eq_left hit] at verdict
    refine Served.block (leafSuccess (vm := vm) user code hu verdict (by simp) engine)
      fun v ⟨hv, _, v1⟩ => ?_
    rw [ite_eq_left flag2] at hv
    exact Served.block (marks (k := 3234) (link := link) user code hv (by decide) v1 (by simp)
      canonical read new apart held) fun w done => marked w (.inr hit) done
  rw [ite_eq_right hit] at verdict
  refine Served.block (leafPlain user code hu verdict ?_) fun v ⟨hv, _⟩ =>
    plain v rfl (by simpa using hit) hv
  have spared := f.clear (l := 0) (n := 16) (off := 265) (k := 1) (.inl (by decide))
    (show 266 ≤ 424 by decide) (show 16 ≤ 424 by decide)
  rw [show sp + word 0 = sp from BitVec.add_zero _] at spared
  refine (effect'.read (f.slot (off := 265) (k := 1) (show 266 ≤ 424 by decide))
    fun q mem => ?_).trans (byte.trans (by decide))
  obtain rfl := List.mem_singleton.mp mem
  exact spared

end BtcLean.Impl.ISA.X86.WitnessTree
