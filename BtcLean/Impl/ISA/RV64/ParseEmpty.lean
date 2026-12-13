import BtcLean.Impl.ISA.RV64.ParseEntry
import BtcLean.Impl.ISA.RV64.NextAccess

/-!
  # Returning from the RV64 parser at normal exhaustion

  Next returns zero on exhaustion. The parser returns the pair of
  words in the error interface. Both are zero after a successful parse.

  Checked claims:
  * With no pending error the parser returns nil and restores SP and g.
  * The empty script returns through the linked Next and parser returns.
  * The caller's saved link and all disjoint reads survive both returns.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra : Word}

/-- The parser has returned a nil interface to the original link with
its caller's stack and goroutine restored. -/
def Success (sp ra g : Word) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 2 = sp + 224 ∧ t.regs 27 = g ∧ t.regs 10 = 0 ∧ t.regs 11 = 0

/-- The false return from Next with no error leads to a nil return from
the parser. The epilogue reads the saved link and both interface words. -/
theorem finish (mapped : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (ex : TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (read : Span p.readable sp 248) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (done : r 10 = 0)
    (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (itab : readLE m (sp + 184) 8 = 0) (data : readLE m (sp + 192) 8 = 0) :
    RunToRet (some p) ⟨btcdRV64CheckScriptParsesBase + 298, r, m⟩
      (fun t => Success sp ra (r 27) t ∧ t.mem = m) := by
  have exec : Need (some p)
      (fun p => TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [done, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, link, even, itab, data]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨⟨aligned, by simpa using read.field 0 8 (by decide)⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩

/-- The two executable functions, parser frame and eight-byte spill
used at normal exhaustion. -/
structure Layout (p : Permissions) (sp : Word) : Prop where
  /-- All parser bytes are executable. -/
  parser : TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size
  /-- The frame and spill area miss the parser code. -/
  separate : DisjointRead sp 248 btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size
  /-- The parser may read its local and argument slots. -/
  read : Span p.readable sp 248
  /-- The parser may write its local and argument slots. -/
  write : Span p.writable sp 248
  /-- All word-aligned fields use a word-aligned frame base. -/
  aligned : sp.toNat % 8 = 0
  /-- The nested tokenizer code is executable. -/
  next : TextAccess p btcdRV64NextBase btcdRV64Next.size
  /-- The nested link spill misses the tokenizer code. -/
  away : Apart (Next.frame sp) btcdRV64NextBase btcdRV64Next.size
  /-- The nested call can save its link. -/
  spill : DataAccess p.writable (Next.frame sp) 8
  /-- The nested return can read its link. -/
  reload : DataAccess p.readable (Next.frame sp) 8

/-- The spill 104 bytes below the parser frame cannot touch any of its slots. -/
theorem below (sp : Word) : Apart (Next.frame sp) sp 248 := by
  intro j hj
  unfold Next.frame
  rw [BitVec.add_comm sp, ← BitVec.sub_sub, BitVec.add_sub_cancel]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  change 8 ≤ (2 ^ 64 - 18446744073709551512 + j % 2 ^ 64) % 2 ^ 64
  omega

/-- The parser's receiver and nested spill meet the entry permissions of Next. -/
theorem Layout.entry (layout : Layout p sp)
    (stack : r 2 = sp) (tok : r 10 = sp + 112)
    (guard : DataAccess p.readable (r 27 + 16) 8) :
    Next.EntryAccess p r := by
  refine ⟨layout.next, guard, by rw [stack]; exact layout.spill,
    by rw [stack]; exact layout.reload, ?_, ?_⟩
  · rw [tok]
    exact layout.read.field 112 88 (by decide)
  · rw [tok]
    exact (Spend.rvSlot (n := 8) layout.read layout.aligned (by decide) (by decide) (by decide)).1

/-- The only write on a stopped Next call is its saved link. -/
def stoppedMemory (m : Memory) (sp : Word) : Memory :=
  store64 m (Next.frame sp) (btcdRV64CheckScriptParsesBase + 298)

/-- On normal exhaustion, the nested Next returns false and the parser
returns the nil error through its original link. -/
theorem exhausted (layout : Layout p sp)
    (parser : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp) (tok : r 10 = sp + 112)
    (link : r 1 = btcdRV64CheckScriptParsesBase + 298)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (stop : Tokenizer.Stopped m (sp + 112))
    (itab : readLE m (sp + 184) 8 = 0) (data : readLE m (sp + 192) 8 = 0)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra) :
    Returns p ⟨btcdRV64NextBase, r, m⟩
      (fun t => Success sp ra (r 27) t ∧ t.mem = stoppedMemory m sp) := by
  have access := layout.entry stack tok guard
  have obj : Apart (Next.frame (r 2)) (r 10) 88 := by
    rw [stack, tok]
    exact (below sp).field 112 88 (by decide)
  obtain ⟨before, ⟨pc, rs, out⟩, path, _, last, dest, _, top, g, zero, mem⟩ :=
    Next.checked_stopped r m access next (by rwa [stack]) (by rw [stack]; exact layout.away)
      obj (by rw [link]; decide +kernel) (by rwa [tok])
  dsimp only at dest top g zero mem
  rw [link] at dest
  rw [stack] at top
  rw [stack, link] at mem
  subst pc out
  have joined := path.tail last
  have loaded := CheckedTrace.mapped joined parser layout.parser.2
  have ret : readLE (stoppedMemory m sp) sp 8 = ra :=
    (read_after_spill _ _ _ _ _ (fun j hj => below sp j (by omega))).trans saved
  have table : readLE (stoppedMemory m sp) (sp + 184) 8 = 0 :=
    (read_after_spill _ _ _ _ _ ((below sp).field 184 8 (by decide))).trans itab
  have payload : readLE (stoppedMemory m sp) (sp + 192) 8 = 0 :=
    (read_after_spill _ _ _ _ _ ((below sp).field 192 8 (by decide))).trans data
  apply Returns.prepend joined
  rw [← g]
  exact finish loaded layout.parser layout.read layout.aligned top zero ret even table payload

/-- A version-zero empty script returns a nil error through the actual
parser and tokenizer RET instructions. The capacity and data pointer
are arbitrary. The final memory is exactly the initialized stack with
one additional saved link below the frame. -/
theorem returns_empty (layout : Layout p sp)
    (parser : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 224) (version : r 10 = 0) (empty : r 12 = 0)
    (even : r 1 &&& ~~~1 = r 1) (guard : DataAccess p.readable (r 27 + 16) 8)
    (outside : DisjointRead sp 248 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat) :
    Returns p ⟨btcdRV64CheckScriptParsesBase, r, m⟩ (fun t =>
      Success sp (r 1) (r 27) t ∧ t.mem = stoppedMemory (initialized m sp r) sp) := by
  have space : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat := by
    have bound := layout.write.1
    rw [BitVec.toNat_add]
    change _ < (sp.toNat + 128) % 2 ^ 64
    omega
  obtain ⟨⟨pc, rs, out⟩, path, dest, link, top, g, tok, mem⟩ :=
    firstNext parser layout.parser layout.separate layout.write layout.aligned layout.read
      stack version guard space
  dsimp only at dest link top g tok mem
  subst pc out
  have ready := receiver m sp r
  obtain ⟨_, len, _, cursor, _, itab, data⟩ := ready
  have done : Tokenizer.Stopped (initialized m sp r) (sp + 112) := by
    right
    rw [len, cursor, empty]
  have slot : readLE (initialized m sp r) sp 8 = r 1 := by simpa using (links m sp r).1
  have free : (readLE (initialized m sp r) (rs 27 + 16) 8).toNat < sp.toNat := by
    rw [g, initialized_framed _ _ _ _ _ outside]
    exact room
  have loaded := CheckedTrace.mapped path parser layout.parser.2
  have token := CheckedTrace.mapped path next layout.next.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at itab data
  apply Returns.prepend path
  rw [← g]
  exact exhausted layout loaded token top tok link (by rwa [g]) free done itab data slot even

/-- All reads outside the initialized frame, spill area and nested
saved link retain their original values. -/
theorem empty_read {a : Word} {n : Nat} (frame : DisjointRead sp 248 a n)
    (belowFrame : Apart (Next.frame sp) a n) :
    readLE (stoppedMemory (initialized m sp r) sp) a n = readLE m a n :=
  (read_after_spill _ _ _ _ _ belowFrame).trans (initialized_framed m sp r _ _ frame)

/-- The caller's link at the top of the parser frame survives the nested call. -/
theorem caller_link (m : Memory) (sp : Word) (r : Nat → Word) :
    readLE (stoppedMemory (initialized m sp r) sp) (sp + 224) 8 = readLE m (sp + 224) 8 :=
  (read_after_spill _ _ _ _ _ ((below sp).field 224 8 (by decide))).trans (links m sp r).2

end BtcLean.Impl.ISA.RV64.Parse
