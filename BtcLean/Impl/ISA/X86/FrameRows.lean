import BtcLean.Impl.ISA.Core.StackRows
import BtcLean.Impl.ISA.X86.FrameState

/-!
  # Byte vectors that a routine copies on x86-64

  A routine fills a new array of byte vectors one by one. For each vector it
  writes a header, requests a block and copies the bytes.

  Checked claims:
  * The finished vectors survive the work on the next one.
  * So do they survive the storage calls for the next one.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs sp new cur q : Word} {A : FrameShape}
  {rest mine blocks extra rs os : List (Word × Nat)} {k l n : Nat}
  {vals news : List (Word × Nat × Word)} {rows done : List StackRow} {outer : Word × Nat}
  {src pc back : Word} {g : Nat → Word} {u : State} {post : State → Prop}

/-- Vectors survive steps in the frame and in ranges apart from them. -/
theorem FrameState.vectors (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base fs A sp rest) (keep : H.Keeps (rs ++ spots sp os) m heap)
    (fit : A.Fits os) (here : RowsAt m cur rows) (part : Part (cur, 24 * rows.length) outer)
    (small : 24 * rows.length < 2 ^ 64) (own : rows ≠ [] → outer ∈ blocks)
    (own' : ∀ b ∈ rowBlocks rows, b ∈ blocks)
    (gap : ∀ r ∈ rs, (rows ≠ [] → Apart r (cur, 24 * rows.length)) ∧
      ∀ b ∈ rowBlocks rows, Apart r b) : RowsAt heap cur rows := by
  by_cases none : rows = []
  · subst none
    exact fun i lt => absurd lt (Nat.not_lt_zero _)
  refine here.keeps keep (size := 24 * rows.length) le_rfl small
    (h.work.owned (r := (cur, 24 * rows.length)) ⟨outer, List.mem_cons_of_mem _
      (List.mem_append_left _ (own none)), part⟩) (fun r mem => ?_)
    (fun b mem => h.owned (own' b mem)) fun r mem b mem' => ?_
  · rcases List.mem_append.mp mem with mem | mem
    · exact (gap r mem).1 none
    · exact (h.away (fixed.stacked fit r mem) _ (own none)).mono_right part
  · rcases List.mem_append.mp mem with mem | mem
    · exact (gap r mem).2 b mem'
    · exact h.away (fixed.stacked fit r mem) b (own' b mem')

/-- The blocks during the copy: the new outer block with room for `n`
headers, the finished vectors and the blocks of the next one. -/
def copyBlocks (new : Word) (n : Nat) (done : List StackRow) (extra : List (Word × Nat)) :
    List (Word × Nat) := (new, 24 * n) :: (rowBlocks done ++ extra)

/-- The vectors `rows` are being copied to the outer block at `new`. The
copies `done` are finished. The blocks `extra` belong to the next one. -/
structure RowCopy {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (A : FrameShape) (sp : Word) (rest mine : List (Word × Nat)) (k : Nat) (m : Memory)
    (vals : List (Word × Nat × Word)) (new : Word) (rows done : List StackRow)
    (extra : List (Word × Nat)) : Prop where
  /-- The variables and the storage. -/
  state : FrameState H S base start A sp rest mine k m vals (copyBlocks new rows.length done extra)
  /-- The finished vectors. -/
  copied : RowsAt m new done
  /-- They have the contents of the first vectors. -/
  same : done.map StackRow.bytes = (rows.take done.length).map StackRow.bytes

/-- The place of the next header. -/
def nextHeader (new : Word) (done : List StackRow) : Word × Nat :=
  (new + word (24 * done.length), 24)

/-- It lies in the new outer block. -/
theorem nextHeader_part (more : done.length < rows.length) (few : rows.length ≤ 8000512) :
    Part (nextHeader new done) (new, 24 * rows.length) := by
  refine Part.at_ (s := (new, 24 * rows.length)) _ 24 ?_
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  omega

/-- The next header is behind the finished ones. -/
private theorem nextHeader_apart (few : done.length ≤ 8000512) :
    Apart (nextHeader new done) (new, 24 * done.length) := by
  refine Apart.behind _ ?_ ?_ <;>
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- There are not more copies than vectors. -/
theorem RowCopy.count (h : RowCopy H S base start A sp rest mine k m vals new rows done extra) :
    done.length ≤ rows.length := by
  have := congrArg List.length h.same
  simp only [List.length_map, List.length_take] at this
  omega

/-- The finished vectors survive changes to the next header, to the blocks
of the next vector and to the frame. -/
theorem RowCopy.kept (h : RowCopy H S base start A sp rest mine k m vals new rows done extra)
    (fixed : FrameFixed p H lib S base fs A sp rest)
    (more : rs ≠ [] → done.length < rows.length) (few : rows.length ≤ 8000512)
    (keep : H.Keeps (rs ++ spots sp os) m heap)
    (own : ∀ r ∈ rs, Part r (nextHeader new done) ∨ ∃ b ∈ extra, Part r b) (fit : A.Fits os) :
    RowsAt heap new done := by
  have count := h.count
  have pairs := List.pairwise_cons.mp (List.pairwise_append.mp h.state.work.apart).1
  have inner := List.pairwise_append.mp pairs.2
  refine h.state.vectors fixed keep fit h.copied (outer := (new, 24 * rows.length))
    (.head (by omega)) (by omega) (fun _ => List.mem_cons_self)
    (fun b mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem)) fun r mem => ?_
  rcases own r mem with part | ⟨b, mem', part⟩
  · exact ⟨fun _ => (nextHeader_apart (by omega)).mono part, fun b mem' =>
      (pairs.1 b (List.mem_append_left _ mem')).mono
        (part.trans (nextHeader_part (more (List.ne_nil_of_mem mem)) few))⟩
  · exact ⟨fun _ => ((pairs.1 b (List.mem_append_right _ mem')).symm.mono part).mono_right
      (.head (by omega)), fun c mem'' => (inner.2.2 c mem'' b mem').symm.mono part⟩

/-- These ranges are parts of the routine's blocks. -/
theorem copyBlocks_parts (more : done.length < rows.length) (few : rows.length ≤ 8000512)
    (own : ∀ r ∈ rs, Part r (nextHeader new done) ∨ ∃ b ∈ extra, Part r b) :
    ∀ r ∈ rs, ∃ q ∈ rest ++ copyBlocks new rows.length done extra, Part r q := by
  intro r mem
  rcases own r mem with part | ⟨b, mem, part⟩
  · exact ⟨_, List.mem_append_right _ List.mem_cons_self, part.trans (nextHeader_part more few)⟩
  · exact ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem)),
      part⟩

/-- Stores to the next header, to the blocks of the next vector and to the
frame. The new variables are given. -/
theorem RowCopy.changes (h : RowCopy H S base start A sp rest mine k m vals new rows done extra)
    (fixed : FrameFixed p H lib S base fs A sp rest) (more : done.length < rows.length)
    (few : rows.length ≤ 8000512) (keep : Changes (rs ++ spots sp os) m heap)
    (own : ∀ r ∈ rs, Part r (nextHeader new done) ∨ ∃ b ∈ extra, Part r b) (fit : A.Fits os)
    (cells : Cells heap sp news) :
    RowCopy H S base start A sp rest mine k heap news new rows done extra :=
  have own' := copyBlocks_parts more few own
  ⟨h.state.changes fixed keep own' fit cells,
    h.kept fixed (fun _ => more) few (h.state.own fixed keep own' fit) own fit, h.same⟩

/-- Stores to the frame alone are possible at any time. -/
theorem RowCopy.frame (h : RowCopy H S base start A sp rest mine k m vals new rows done extra)
    (fixed : FrameFixed p H lib S base fs A sp rest) (few : rows.length ≤ 8000512)
    (keep : Changes (spots sp os) m heap) (fit : A.Fits os) (cells : Cells heap sp news) :
    RowCopy H S base start A sp rest mine k heap news new rows done extra :=
  ⟨h.state.changes (rs := []) fixed keep (by simp) fit cells, h.kept (rs := []) fixed (by simp)
    few (h.state.own (rs := []) fixed keep (by simp) fit) (by simp) fit, h.same⟩

/-- Stores that miss the frame keep the variables. -/
theorem RowCopy.store (h : RowCopy H S base start A sp rest mine k m vals new rows done extra)
    (fixed : FrameFixed p H lib S base fs A sp rest) (above : Clearance A vals)
    (more : done.length < rows.length) (few : rows.length ≤ 8000512) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Part r (nextHeader new done) ∨ ∃ b ∈ extra, Part r b) :
    RowCopy H S base start A sp rest mine k heap vals new rows done extra := by
  have keep' : Changes (rs ++ spots sp []) m heap := by simpa [spots] using keep
  have own' := copyBlocks_parts (rest := rest) more few own
  exact h.changes fixed more few keep' own (by simp [FrameShape.Fits]) (h.state.kept fixed
    (h.state.own fixed keep' own' (by simp [FrameShape.Fits])) own' (by simp) above.fits)

/-- The header at `dst` describes a full block of `l` bytes at `q` whose
contents are not counted yet. -/
def FreshHeader (m : Memory) (dst q : Word) (l : Nat) : Prop :=
  readLE m dst 8 = q ∧ readLE m (dst + 8#64) 8 = q ∧ readLE m (dst + 16#64) 8 = q + word l

/-- The next header survives changes to its block and to the frame. -/
theorem RowCopy.header (h : RowCopy H S base start A sp rest mine k m vals new rows done extra)
    (fixed : FrameFixed p H lib S base fs A sp rest) (more : done.length < rows.length)
    (few : rows.length ≤ 8000512) (keep : H.Keeps (rs ++ spots sp os) m heap)
    (own : ∀ r ∈ rs, ∃ b ∈ extra, Part r b) (fit : A.Fits os)
    (header : FreshHeader m (nextHeader new done).1 q l) :
    FreshHeader heap (nextHeader new done).1 q l := by
  have at_ (o : Word) (le : o.toNat + 8 ≤ 24) : readLE heap ((nextHeader new done).1 + o) 8 =
      readLE m ((nextHeader new done).1 + o) 8 := by
    have part : Part ((nextHeader new done).1 + o, 8) (new, 24 * rows.length) :=
      (Part.at_ (s := nextHeader new done) o 8 le).trans (nextHeader_part more few)
    have outer : (new, 24 * rows.length) ∈ copyBlocks new rows.length done extra :=
      List.mem_cons_self
    refine keep.read (h.state.work.owned (r := (_, 8))
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ outer), part⟩)
      (Clear.apart (r := (_, 8)) fun r mem => ?_)
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨b, mem, inner⟩ := own r mem
      have pairs := List.pairwise_cons.mp (List.pairwise_append.mp h.state.work.apart).1
      exact ((pairs.1 b (List.mem_append_right _ mem)).symm.mono inner).mono_right part
    · exact (h.state.away (fixed.stacked fit r mem) _ outer).mono_right part
  have zero := at_ 0#64 (by decide)
  rw [BitVec.add_zero] at zero
  exact ⟨zero.trans header.1, (at_ 8#64 (by decide)).trans header.2.1,
    (at_ 16#64 (by decide)).trans header.2.2⟩

/-- The return link of a call changes nothing. -/
theorem RowCopy.call (h : RowCopy H S base start A sp rest mine k m vals new rows done extra)
    (fixed : FrameFixed p H lib S base fs A sp rest) (above : Clearance A vals)
    (few : rows.length ≤ 8000512) (call : Calling sp fs g m pc back u) :
    RowCopy H S base start A sp rest mine k u.mem vals new rows done extra :=
  h.frame fixed few (callChanges call) fixed.link (h.state.call fixed above call).cells

/-- The block of the next vector is requested. A large request uses up several
units of the room. -/
theorem RowCopy.createLarge
    (h : RowCopy H S base start A sp rest mine (k + units n) m vals new rows done [])
    (fixed : FrameFixed p H lib S base fs A sp rest) (above : Clearance A vals)
    (few : rows.length ≤ 8000512) (call : Calling sp fs g m (HeapService.new).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word n)
    (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 ≠ 0 →
      RowCopy H S base start A sp rest mine k v.mem vals new rows done [(v.regs 0, n)] →
      Served p lib post v) : Served p lib post u := by
  have h1 := h.call fixed above few call
  refine h1.state.createLarge fixed above call df user count pos limit
    fun v site some keep state => ?_
  refine next v site some ⟨state.perm ?_, h1.kept (rs := []) (os := callSlots) fixed (by simp)
    few keep (by simp) fixed.calls, h.same⟩
  simpa [copyBlocks] using (List.perm_append_singleton (v.regs 0, n)
    ((new, 24 * rows.length) :: rowBlocks done)).symm

/-- The block of the next vector is requested. -/
theorem RowCopy.create
    (h : RowCopy H S base start A sp rest mine (k + 1) m vals new rows done [])
    (fixed : FrameFixed p H lib S base fs A sp rest) (above : Clearance A vals)
    (few : rows.length ≤ 8000512) (call : Calling sp fs g m (HeapService.new).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word n)
    (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 ≠ 0 →
      RowCopy H S base start A sp rest mine k v.mem vals new rows done [(v.regs 0, n)] →
      Served p lib post v) : Served p lib post u :=
  RowCopy.createLarge (by rw [units_one limit]; exact h) fixed above few call df user count pos
    (limit.trans (by decide)) next

/-- The bytes of the next vector are copied. -/
theorem RowCopy.move (h : RowCopy H S base start A sp rest mine k m vals new rows done extra)
    (fixed : FrameFixed p H lib S base fs A sp rest) (above : Clearance A vals)
    (more : done.length < rows.length) (few : rows.length ≤ 8000512)
    (call : Calling sp fs g m (HeapService.move).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (short : n < 2 ^ 47) (dst : u.regs 7 = q)
    (from_ : u.regs 6 = src) (count : u.regs 2 = word n) (own : (q, n) ∈ extra)
    (read : UserSpan p.readable src n) (away : Apart S (src, n))
    (header : FreshHeader m (nextHeader new done).1 q l)
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 = q →
      ShaReply.argument v.mem q (word n) = ShaReply.argument u.mem src (word n) →
      FreshHeader v.mem (nextHeader new done).1 q l →
      RowCopy H S base start A sp rest mine k v.mem vals new rows done extra →
      Served p lib post v) : Served p lib post u := by
  have h1 := h.call fixed above few call
  have fresh := h.header (rs := []) (os := [(18446744073709551608#64, 8)]) fixed more few
    (h.state.own (rs := []) fixed (callChanges call) (by simp) fixed.link) (by simp) fixed.link
    header
  refine h1.state.move fixed above call df user short dst from_ count
    (List.mem_cons_of_mem _ (List.mem_append_right _ own)) read away
    fun v site at_ keep same state => ?_
  have inside : ∀ r ∈ [(q, n)], ∃ b ∈ extra, Part r b :=
    List.forall_mem_singleton.mpr ⟨_, own, .refl⟩
  exact next v site at_ same
    (h1.header (rs := [(q, n)]) (os := callSlots) fixed more few keep inside fixed.calls fresh)
    ⟨state, h1.kept (rs := [(q, n)]) (os := callSlots) fixed (fun _ => more) few keep
      (fun r mem => .inr (inside r mem)) fixed.calls, h.same⟩

/-- One more vector is finished. Its header lies in the outer block and its
block is among those of the routine. -/
theorem RowCopy.snoc {row : StackRow}
    (h : RowCopy H S base start A sp rest mine k m vals new rows done row.blocks)
    (more : done.length < rows.length) (at_ : row.At m (nextHeader new done).1)
    (bytes : row.bytes = rows[done.length].bytes) :
    RowCopy H S base start A sp rest mine k m vals new rows (done ++ [row]) [] := by
  refine ⟨?_, h.copied.snoc at_, ?_⟩
  · have := h.state
    simpa only [copyBlocks, rowBlocks_snoc, List.append_nil] using this
  · rw [List.length_append, List.map_append, h.same, List.length_singleton,
      List.take_add_one, List.map_append, List.getElem?_eq_getElem more, List.map_singleton,
      bytes]
    rfl

end BtcLean.Impl.ISA.X86
