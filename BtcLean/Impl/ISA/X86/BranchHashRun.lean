import BtcLean.Impl.ISA.TreeCost
import BtcLean.Impl.ISA.X86.BranchHash

/-!
  # The branch hash of btcd on x86-64

  This module joins the blocks of tapBranchHash with the calls between them.

  Checked claims:
  * For two nodes of 32 bytes the function writes the BIP341 branch hash to
    the result area of its caller.
  * It changes only its result area, its spill slots, the unused stack and
    free heap memory.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link a b : Word}
  {D depth e fee cost most : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {left right : List UInt8}

/-- After the comparison the function hashes the two nodes in their order. -/
theorem branchPair (tools : TreeTools p lib H I start e fee most) (reach : 8 + e ≤ depth)
    (h : InBranch p H sp g depth I start first (Calls btcdAMD64MakeSliceBase (branch + 213) sp g)
      (sortedFields link a b) cost s)
    (type : s.regs 0 = btcdAMD64ByteTypeBase) (empty : s.regs 3 = 0) (size : s.regs 1 = word 64)
    (spanA : Span (fun x => p.readable x ∧ I x) a 32)
    (spanB : Span (fun x => p.readable x ∧ I x) b 32)
    (bytesA : ShaReply.argument start a 32 = left) (bytesB : ShaReply.argument start b 32 = right)
    (canonical : link.toNat < 2 ^ 47) (short : 64 ≤ most)
    (room : cost + pairCost H fee ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 216) g t ∧
      ShaReply.argument t.mem (sp + word 216) 32 =
        Secp256k1.taggedHash "TapBranch" (left ++ right) ∧
      GoLocals writerAssert p H ⟨sp, depth, 296⟩ g I start first branchArea []
        (cost + pairCost H fee) t.mem) s := by
  unfold pairCost at room ⊢
  have user := tools.base.user
  have push : 8 ≤ depth := by omega
  have code := tools.texts (branch, btcdAMD64TapBranchHash) (by simp [treeTexts])
  refine h.slice tools reach type empty size short (by omega) (of_decide_eq_true rfl)
    (by decide) (by decide) fun t o t0 own ht => ?_
  refine .block (branchFirst user code ht.restart push t0) fun u ⟨hu, u0, u3, u1⟩ => ?_
  have own := (ht.keeps hu own (by decide)).1
  have hu := ht.resume hu
  refine hu.move tools push own (off := 0) (n := 32) (u0.trans (BitVec.add_zero _).symm) u3 u1
    (by decide) (by decide) (spanA.mono fun _ h => h.1) fun t ht own copied _ => ?_
  have gotA : ShaReply.argument t.mem o 32 = left := by
    rw [show o + word 0 = o from BitVec.add_zero _] at copied
    exact copied.trans ((hu.locals.frame.argument (len := 32) (spanA.mono fun _ h => h.2)).trans
      bytesA)
  refine .block (branchSecond user code ht.restart push) fun u ⟨hu, u0, u3, u1⟩ => ?_
  have ⟨own, same⟩ := ht.keeps hu own (by decide)
  have gotA := (same 32 (by decide) (by decide)).trans gotA
  have hu := ht.resume hu
  refine hu.move tools push own (off := 32) (n := 32) u0 u3 u1 (by decide) (by decide)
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
  refine .block (branchMessage user code (tools.tags .branch).1 ht.restart push)
    fun u ⟨hu, u0, len, u7, u6, u8⟩ => ?_
  have ⟨own, same⟩ := ht.keeps hu own (by decide)
  have both := (same 64 (by decide) (by decide)).trans both
  have hu := ht.resume hu
  refine hu.tagged tools .branch reach (msg := left ++ right) u0 len u7 ⟨u6, u8⟩
    (off := 176) (by decide) (by decide) (by decide) (.head _)
    (by rw [size]; exact .tail _ (.tail _ (.head _)))
    (.tail _ (.head _)) (by rw [size]; decide) (own _ (.head _)).1 (by rw [size])
    (by rw [size]; exact both) (by rw [size]; exact short) (of_decide_eq_true rfl) (by decide)
    (by omega) fun v hv fresh _ hash => ?_
  refine .block (branchReturn user code hv (by simp) canonical fresh)
    fun w ⟨run, bytes, locals⟩ => .done ⟨run, bytes.trans hash, ?_⟩
  exact locals.weaken (by omega)

/-- The function writes the branch hash to the result area. -/
theorem branchRun (tools : TreeTools p lib H I s.mem e fee most) (call : Calls branch link S g s)
    (frame : GoFrame p H ⟨S, D, 80⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 8 ≤ e ∧ e + 224 ≤ D)
    (one : SliceArg p H ⟨S, D, 80⟩ s.mem (s.regs 0) (s.regs 3) (s.regs 1) left)
    (two : SliceArg p H ⟨S, D, 80⟩ s.mem (s.regs 7) (s.regs 6) (s.regs 8) right)
    (sizes : left.length = 32 ∧ right.length = 32) (short : 64 ≤ most)
    (room : pairCost H fee ≤ H.room s.mem) :
    Served p lib (Hashed p H S g link 80 (Script.Taproot.tapBranchHash left right)
      (pairCost H fee) s) s := by
  -- Both nodes become inputs of the function.
  have sourceA := one.source
  have sourceB := two.source
  have lenA := one.size
  have lenB := two.size
  rw [sizes.1] at sourceA lenA
  rw [sizes.2] at sourceB lenB
  obtain ⟨os, list⟩ : ∃ os, os = [(s.regs 0, 32), (s.regs 7, 32)] := ⟨_, rfl⟩
  have wide : GoFrame p H ⟨S, D, 80⟩ g (Among I os) s.mem s.mem := frame.sources fun r mem => by
    simp only [list, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact sourceA
    exact sourceB
  have tools : TreeTools p lib H (Among I os) s.mem e fee most := tools.widen frame
  have dataA := Among.span (I := I) (os := os) (r := (s.regs 0, 32)) sourceA.1
    (by rw [list]; exact .head _)
  have dataB := Among.span (I := I) (os := os) (r := (s.regs 7, 32)) sourceB.1
    (by rw [list]; exact .tail _ (.head _))
  generalize Among I os = J at *
  have user := tools.base.user
  have code := tools.texts (branch, btcdAMD64TapBranchHash) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨S, D, 80⟩ g J s.mem s.mem [(0, 80)] [] 0 s.mem :=
    ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have bytesA : ShaReply.argument s.mem (s.regs 0) 32 = left := by
    rw [← one.bytes, lenA]
    rfl
  have bytesB : ShaReply.argument s.mem (s.regs 7) 32 = right := by
    rw [← two.bytes, lenB]
    rfl
  have finish {hash : List UInt8} {t : State} (done : Runs link (S - word 216 + word 216) g t ∧
      ShaReply.argument t.mem (S - word 216 + word 216) 32 = hash ∧
      GoLocals writerAssert p H ⟨S - word 216, D - 216, 296⟩ g J s.mem s.mem branchArea []
        (0 + 0 + pairCost H fee) t.mem) : Hashed p H S g link 80 hash (pairCost H fee) s t := by
    obtain ⟨run, bytes, locals⟩ := done
    rw [BitVec.sub_add_cancel] at run bytes
    refine ⟨run, bytes, ?_⟩
    have done := closed (k := 216) (area := [(0, 80)])
      (locals.weaken (more := pairCost H fee) (by omega)) wide (by omega)
    simpa [GoLocals.parts, word] using done.effect
  refine .block (branchEnter user code base (by omega) call rfl lenA rfl lenB)
    fun u ⟨hu, u0, u3, u1, u7, u6, u8⟩ => ?_
  have inner := hu.locals.frame
  have slice {ptr len cap : Word} {bytes : List UInt8}
      (arg : SliceArg p H ⟨S, D, 80⟩ s.mem ptr len cap bytes) (size : bytes.length = 32)
      (span : Span (fun x => p.readable x ∧ J x) ptr 32) :
      SliceArg p H ⟨u.regs 4, e, 8⟩ u.mem ptr len cap bytes := by
    refine ⟨arg.size, arg.room, ?_, (inner.argument ?_).trans arg.bytes⟩
    · rw [size]
      exact hu.run.source inner (by omega) (by decide)
        (.input inner (span.mono fun _ h => h.1) (span.mono fun _ h => h.2))
    rw [arg.length, size]
    exact span.mono fun _ h => h.2
  refine (tools.calls.compare J s.mem left right u (hu.run.enter inner
    (tools.texts (_, btcdAMD64BytesCompare) (by simp [treeTexts])) (by omega) (by decide))
    (by rw [u0, u3, show (32 : Word) = _ from lenA.symm, u1]; exact slice one sizes.1 dataA)
    (by rw [u7, u6, show (32 : Word) = _ from lenB.symm, u8]; exact slice two sizes.2 dataB)
    (by omega) (by omega)).run
    fun t ⟨back, larger, effect⟩ => ?_
  have ht := hu.reply (n := 0) (by omega) back (effect.mono fun _ no => by cases no)
    (of_decide_eq_true rfl) (by decide) (by decide)
  refine .block (branchSort user code ht (by omega)) fun u ⟨hu, u0, u3, u1⟩ => ?_
  unfold Script.Taproot.tapBranchHash
  by_cases swap : Script.Taproot.bytesLe left right = false
  · simp only [larger.mpr swap, ↓reduceIte] at hu
    rw [ite_eq_right (by simp [swap])]
    exact (branchPair tools (by omega) hu u0 u3 u1 dataB dataA bytesB bytesA call.canonical short
      (by omega)).bind fun t done => .done (finish done)
  simp only [show ¬0 < (t.regs 0).toInt from fun h => swap (larger.mp h), ↓reduceIte] at hu
  rw [ite_eq_left (by simpa using swap)]
  exact (branchPair tools (by omega) hu u0 u3 u1 dataA dataB bytesA bytesB call.canonical short
    (by omega)).bind fun t done => .done (finish done)

end BtcLean.Impl.ISA.X86.Taproot
