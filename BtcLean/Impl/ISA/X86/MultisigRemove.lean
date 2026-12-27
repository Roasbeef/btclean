import BtcLean.Impl.ISA.X86.BaseVerifyRun
import BtcLean.Impl.ISA.X86.MultisigExtra
import BtcLean.Impl.ISA.X86.MultisigRemoving
import BtcLean.Impl.ISA.X86.RemovalRun

/-!
  # The signatures leave the script code in btcd's opcodeCheckMultiSig on x86-64

  Checked claims:
  * One pass of the loop removes the pushes of one signature.
  * After the loop the script code is the one of the Script rule for a legacy
    script.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {C : Word → Prop}
  {sp g vm link keys sigs src rec ptr : Word} {depth : Nat} {c : Call} {cur : Cursor}
  {index i n k len cap size room cost fee hashFee checkFee : Nat} {flags : Script.Flags}
  {script code : List UInt8} {start first : Memory} {s : State} {w : Nat → Word}
  {recs : List Word} {x : Item}

/-- The offset of a cell in the way the code computes it. -/
theorem scaled (i : Nat) : word i <<< 3 = word (8 * i) := by
  rw [word, word, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 i = x
  bv_decide

/-- The loop loads a signature from its record and calls removeSignature. -/
theorem askRemoval (h : Kept p H layout sp g depth I start first
      (dummyWords vm link keys sigs n k ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 1976) sp g s) (t1 : s.regs 1 = word i)
    (t2 : s.regs 2 = src) (t10 : s.regs 10 = word size)
    (t9 : s.regs 9 = word room) (more : i < k) (small : k < 2 ^ 63)
    (cell : UserSpan p.readable (sigs + word (8 * i)) 8 ∧
      readLE s.mem (sigs + word (8 * i)) 8 = rec)
    (apart : DisjointRead (sp + word 240) 8 (sigs + word (8 * i)) 8)
    (read : UserSpan p.readable rec 24) (slice : SliceAt s.mem rec ptr (word len) (word cap))
    (apart' : DisjointRead (sp + word 240) 8 rec 24) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        ((240, 8, word i) :: dummyWords vm link keys sigs n k ++ buffers w) cost m ∧
      Enters btcdAMD64RemoveSignatureBase (here + 2038) sp g m u ∧ u.regs 0 = src ∧
        u.regs 3 = word size ∧ u.regs 1 = word room ∧ u.regs 7 = ptr ∧ u.regs 6 = word len := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have int {i : Nat} (small : i < 2 ^ 63) : (word i).toInt = i := word_signed small
  refine from_pc run.pc ?_
  go_step text run [known% h 112 8 (word k), t1]
  refine ⟨h.get user 112 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [int (i := k) small, int (i := i) (by omega)]
    simpa using (show ¬(k : Int) ≤ i by omega))]
  go_step text run [t1]
  have ⟨one, two, three⟩ := slice
  refine ⟨h.grant user 240 8 (by decide), ?_⟩
  have h := h.save (w := word i) (x := word i) 240 8 (of_decide_eq_true rfl) (by decide)
    (read_word _ _ s.mem)
  have text := code.now h.frame
  have cell' := (apart.read_store s.mem (word i)).trans cell.2
  have one' := ((apart'.field 0 8 (by decide)).read_store s.mem (word i)).trans one
  have two' := ((apart'.field 8 8 (by decide)).read_store s.mem (word i)).trans two
  have three' := ((apart'.field 16 8 (by decide)).read_store s.mem (word i)).trans three
  rw [show rec + BitVec.ofNat 64 0 = rec from BitVec.add_zero _] at one'
  have at_ := scaled i
  change CheckedArrives p ⟨_, _, _, storeLE 8 s.mem (sp + word 240) (word i), _⟩ _
  generalize storeLE 8 s.mem (sp + word 240) (word i) = m at h text cell' one' two' three' ⊢
  change readLE m (rec + 8) 8 = _ at two'
  change readLE m (rec + 16) 8 = _ at three'
  go_step text run [known% h 280 8 sigs, t1, at_, cell', one', two', three']
  exact ⟨h.get user 280 8 (by decide), cell.1, by simpa using read.field 0 8 (by decide),
    read.field 8 8 (by decide), read.field 16 8 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, t2, t10, t9, rfl, rfl⟩

/-- The policy bit that forbids a signature in the script code is clear. -/
theorem flagWord_code (flags : Script.Flags) : (Spend.flagWord flags).getLsbD 20 = false := by
  cases flags
  decide +revert +kernel

/-- The loop goes on with the shorter script code. -/
theorem nextRemoval (h : Kept p H layout sp g depth I start first
      ((240, 8, word i) :: dummyWords vm link keys sigs n k) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 2038) sp g s)
    (flagsAt : UserSpan p.readable vm 4 ∧ readLE s.mem vm 4 = Spend.flagWord flags) :
    CheckedArrives p s fun u => (Runs (here + 1976) sp g u ∧ u.regs 0 = vm ∧
        u.regs 1 = word (i + 1)) ∧ u.regs 2 = s.regs 0 ∧ u.regs 10 = s.regs 3 ∧
        u.regs 9 = s.regs 1 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 632 8 vm, flagsAt.2]
  refine ⟨h.get user 632 8 (by decide), flagsAt.1, ?_⟩
  rw [Spend.flagWord_loaded, flagWord_code, ite_eq_left (by decide)]
  go_step text 1976 run [known% h 240 8 (word i), known% h 632 8 vm, word_succ]
  exact ⟨h.get user 240 8 (by decide), h.get user 632 8 (by decide), by dsimp only; decide, _,
    .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- One pass of the loop. -/
theorem Removing.pass
    (at_ : Removing p H I sp depth c flags start first keys sigs recs cost i code s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (all : recs.length = c.sigs.length) (order : c.sigs.reverse[i]? = some x)
    (room : cost + Removal.charge H code x.bytes ≤ H.room first) :
    Served p lib (Removing p H I sp depth c flags start first keys sigs recs
      (cost + Removal.charge H code x.bytes) (i + 1)
      (findAndDelete code (pushEncoding x.bytes))) s := by
  obtain ⟨run, ⟨_, t1⟩, ⟨src, cap, t2, t10, t9, coded⟩, paused, tables, young⟩ := at_
  have lt : i < c.sigs.length := by simpa using (List.getElem?_eq_some_iff.mp order).1
  have limit := env.counts
  have user := needs.user
  have some' := needs.deep
  obtain ⟨rec, found⟩ : ∃ rec, recs[i]? = some rec :=
    ⟨recs[i], List.getElem?_eq_getElem (by omega)⟩
  have mem := List.mem_of_getElem? found
  have item : x ∈ c.items := by
    have := List.mem_reverse.mp (List.mem_of_getElem? order)
    simp [Call.items, this]
  obtain ⟨own, bytes, short, -⟩ := env.items x item
  have span : 8 * i + 8 ≤ 8 * c.sigs.length := by omega
  have cell := tables.sigBlock.own.read.field (8 * i) 8 span
  have block := tables.blocks rec mem
  have low {b : Word} {n : Nat} (o : Block p H I sp c.vm depth b n s.mem) :
      DisjointRead (sp + word 240) 8 b n := by
    have := ((o.below paused.lower).field 240 8 (by decide)).flip
    exact this
  -- The opcode calls removeSignature.
  refine .block (askRemoval paused.begin needs.code user some' run t1 t2 t10 t9 lt (by omega)
    ⟨user.read cell, tables.cells i rec found⟩ ((low tables.sigBlock).field (8 * i) 8 span)
    (user.read (by simpa using block.own.read.field 0 24 (by decide)))
    (tables.held i rec x found order).slice
    (by simpa using (low block).field 0 24 (by decide)))
    fun t ⟨m, k, enters, t0, t3, t1, t7, t6⟩ => ?_
  have ⟨h, e⟩ := paused.finish (l' := (240, 8, word i) :: poppedWords c keys sigs) k
  have tables := tables_far tables paused.lower e far_frame
  have coded := scripted_frame coded paused.frame e
  obtain ⟨d, deep, removal⟩ := needs.remove
  have k0 := h.begin.entered enters some'
  have grown := (enters.hidden h.frame some').grown
  have used := h.grown.room
  have more := grown.room
  have data := seen_source h.frame own
  refine (Removal.removeSignature_run (enters.enter h.frame removal.code (d := 184 + d) deep
    (by decide) (by decide)) removal le_rfl (h.begin.passes enters deep (by decide) coded.source)
    (fun i hi => (k0.same coded.source i hi).trans (coded.bytes i hi)) coded.small coded.room.1
    coded.room.2 (h.begin.passes enters deep (by decide) data)
    (fun i hi => (k0.same data i hi).trans ((h.frame.same _ (own.2 i hi).2).trans (bytes i hi)))
    short (by omega) t0 t3 t1 t7 t6).bind fun u ⟨back, out, _, effect⟩ => ?_
  have k1 := k0.rebase.replied enters some' effect (of_decide_eq_true rfl) (by decide)
  have ⟨h2, e2⟩ := h.finish (k0.join k1)
  have tables2 := tables_far tables h.lower e2 far_frame
  have source := out.source k0.frame k1 (k0.source coded.source)
  obtain ⟨size, capAt, fits, top⟩ := out.capacity coded.room.1 coded.room.2
  have less := BaseVerify.deleted_length code x.bytes
  have small := coded.small
  -- The rest of the script code is an input of the opcode or a new object.
  have clear : ∀ q ∈ recs, DisjointRead q 32 (u.regs 0)
      (findAndDelete code (pushEncoding x.bytes)).length := fun q one => by
    rcases out.place with ⟨same, r0, _⟩ | ⟨n, le, _, _, _, new⟩
    · rw [same, r0]
      exact coded.clear q one
    have far := GoHeap.free_apart new.free ((tables.blocks q one).own.safe.mono
      fun _ safe => (safe.grown grown).live)
    have far := far.flip.field 0 (findAndDelete code (pushEncoding x.bytes)).length (by omega)
    simpa using far
  -- The opcode goes on with it.
  refine Served.block (nextRemoval h2.stage.kept needs.code user (enters.back back)
    (env.flags_now user h2.frame)) fun v ⟨⟨run, v0, v1⟩, v2, v10, v9, same⟩ => .done ?_
  refine ⟨run, ⟨v0, v1⟩, ⟨u.regs 0, size, v2, v10.trans out.len, v9.trans capAt, ?_⟩, ?_, ?_, young⟩
  · rw [same]
    exact ⟨source, out.stored, clear, ⟨fits, top⟩, by omega⟩
  · rw [same]
    exact (h2.forget fun q mem => .tail _ mem).weaken (by omega)
  rwa [same]

/-- What the removal of the signatures takes from the heap. -/
def removalCost (H : GoHeap) (code : List UInt8) : List (List UInt8) → Nat
  | [] => 0
  | sig :: rest =>
    Removal.charge H code sig + removalCost H (findAndDelete code (pushEncoding sig)) rest

/-- The loop removes all signatures. -/
theorem Removing.finish {rest : List Item}
    (at_ : Removing p H I sp depth c flags start first keys sigs recs cost i code s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (all : recs.length = c.sigs.length) (left : c.sigs.reverse.drop i = rest)
    (within : i ≤ c.sigs.length)
    (room : cost + removalCost H code (rest.map Item.bytes) ≤ H.room first) :
    Served p lib (Removing p H I sp depth c flags start first keys sigs recs
      (cost + removalCost H code (rest.map Item.bytes)) c.sigs.length
      ((rest.map Item.bytes).foldl (fun code sig => findAndDelete code (pushEncoding sig)) code))
      s := by
  induction rest generalizing i code cost s with
  | nil =>
    obtain rfl : i = c.sigs.length := by
      have := List.drop_eq_nil_iff.mp left
      rw [List.length_reverse] at this
      omega
    exact .done at_
  | cons x rest ih =>
    have order : c.sigs.reverse[i]? = some x := by
      rw [← List.head?_drop, left]
      rfl
    have next : c.sigs.reverse.drop (i + 1) = rest := by
      rw [← List.tail_drop, left]
      rfl
    have inside : i < c.sigs.length := by simpa using (List.getElem?_eq_some_iff.mp order).1
    simp only [List.map_cons, removalCost, List.foldl_cons, ← Nat.add_assoc] at room ⊢
    exact (at_.pass env needs all order (by omega)).bind fun t done => ih done next inside room

end BtcLean.Impl.ISA.X86.Multisig
