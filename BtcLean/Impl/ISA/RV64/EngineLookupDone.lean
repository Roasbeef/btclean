import BtcLean.Impl.ISA.RV64.EngineLookupCall
import BtcLean.Impl.ISA.RV64.FetchPrevOutStore

/-!
  # RV64 NewEngine with a fetcher for the spent output

  The caller passes a hash cache and a fetcher. For a witness program the
  constructor looks up the output that the signed input spends.

  Checked claims:
  * The constructor calls the allocator once and the fetcher once, and returns
    the engine with a nil error.
  * The engine holds a table with one entry for each input. The entry of the
    signed input is the answer of the fetcher.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.FetchPrevOut (Held GivesTable GivesOutput ViaTable ViaFetch)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m model : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp vm pair script len cap main alt n rows row method out : Word}
  {s : State}

/-- What the outside calls of the lookup must keep: the live bytes, the engine,
the script array, both stacks and the frame of the lookup. -/
def duringLookup (live : Word → Prop) (sp vm pair main alt : Word) (x : Word) : Prop :=
  withObject (withObject (roots live vm pair) main (24 * 1003)) alt (24 * 1000) x ∨
    Held (lookup sp) x

/-- The bytes of the frame that stay. -/
theorem held_span {low : Word} {off k : Nat} (room : low.toNat + 168 ≤ 2 ^ 64)
    (fits : off + k ≤ 8 ∨ 96 ≤ off ∧ off + k ≤ 168) : Span (Held low) (low + word off) k := by
  refine ⟨by rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]; omega, fun i lt => ?_⟩
  have eq : low + word off + BitVec.ofNat 64 i - low = word (off + i) := by
    rw [word, word, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 off = x
    generalize BitVec.ofNat 64 i = y
    bv_decide
  unfold Held
  rw [eq, word, BitVec.toNat_ofNat]
  omega

private theorem slot (i : Word) : i <<< 3 = word (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, word, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The entry of an input lies in the table. -/
theorem entry_span {allow : Word → Prop} {q i : Word} (span : Span allow q (8 * n.toNat))
    (inside : i.toNat < n.toNat) : Span allow (q + i <<< 3) 8 := by
  rw [slot]
  exact span.field _ _ (by omega)

/-- The entry of an input lies outside the live bytes. -/
theorem entry_apart {low q i a : Word} {k : Nat} (table : Allocated p live low q (8 * n.toNat))
    (inside : i.toNat < n.toNat) (span : Span live a k) : DisjointRead (q + i <<< 3) 8 a k := by
  rw [slot]
  exact ((table.apart span).flip.field (8 * i.toNat) 8 (by omega)).flip

/-- With a fetcher the constructor returns the engine with the table of the
lookup and a nil error. -/
theorem ReadyWith.finishLookup
    (h : ReadyWith model p live sp vm pair m r script len cap main alt s)
    (first : s.regs 10 = r 13 ∧ s.regs 11 = r 14)
    (look : LookupInput p live sp m r n rows row method)
    (program : readLE model (vm + 392) 8 ≠ 0) (cache : r 17 ≠ 0)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (src : Transaction p live sp (r 13)) (free : StackClear live sp) (engine : Clear sp vm 440)
    (array : Clear sp pair 48)
    (fetch : Loaded live sp m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (read : Span p.readable (lookup sp) 168) (write : Span p.writable (lookup sp) 168)
    (guard : DataAccess p.readable (r 27 + 16) 8) (stable : Span live (r 27 + 16) 8)
    (apart : DisjointRead sp 296 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (stack : r 2 = sp + 200) (even : r 1 &&& ~~~1 = r 1)
    (tables : GivesTable p (duringLookup live sp vm pair main alt) respond s (lookup sp) (r 27) n)
    (outputs : ∀ q u, ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 27)
        n q s u →
      GivesOutput p (withObject (duringLookup live sp vm pair main alt) q (8 * n.toNat)) respond m
        u (lookup sp) (r 27) method (r 18) row out) :
    ∃ q u, ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 27) n q s u ∧
      ∃ before t, ViaFetch p (withObject (duringLookup live sp vm pair main alt) q (8 * n.toNat))
          respond m (lookup sp) (r 27) method (r 18) row out u before ∧
        (∃ k, BtcLean.Impl.ISA.RV64.fetch before = some (.jalr 0 1 0, k)) ∧
        CheckedStep p before t ∧
        SuccessWith (withOutputs model vm q n n) p live sp vm pair m r script len cap main alt t ∧
        readLE t.mem (q + r 14 <<< 3) 8 = out := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, top, thread, ptr, firstStack, second, data⟩ := id h
  dsimp only at addr top thread ptr data first
  subst pc
  have image := (env.after data.kept).engine
  have saved := data.saved
  have base : lookup sp + 128 = sp := by
    unfold lookup
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  obtain ⟨⟨pc, args, mem⟩, go, dest, link, top', tg, itab, self, same, a10, a11⟩ :=
    callFetch image.1 image.2.1 data.engine.1.2.1 data.engine.2.2.1 env.read env.aligned top ptr
      (by rw [data.bytes.read 392 8 (by decide)]; exact program)
      (fun zero => cache (saved.hashCache.symm.trans zero)) saved.itab saved.fetcher
  dsimp only at dest link top' tg itab self same a10 a11
  subst pc mem
  obtain ⟨a, ask, call, spill, data1⟩ := look.asks data env support src free engine array fetch
    write guard stable apart room top' (tg.trans thread) (a10.trans first.1)
    (a11.trans first.2) itab
  obtain ⟨⟨pc, r2, m2⟩, answer, back, storage⟩ := tables a (go.trans ask) call
  dsimp only at storage
  have kept := back.2.2.2
  dsimp only at kept
  have sp2 : r2 2 = lookup sp := back.2.1.trans call.stack
  have g2 : r2 27 = r 27 := back.2.2.1.trans call.thread
  have pc2 : pc = btcdRV64FetchInputPrevOutBase + 86 := back.1.trans call.link
  subst pc2
  have wide := read.1
  have hold (off : Nat) (fits : off + 8 ≤ 8 ∨ 96 ≤ off ∧ off + 8 ≤ 168) :
      Span (duringLookup live sp vm pair main alt) (lookup sp + word off) 8 :=
    (held_span wide fits).mono fun _ => .inr
  have keep (off : Nat) (fits : off + 8 ≤ 8 ∨ 96 ≤ off ∧ off + 8 ≤ 168) :
      readLE m2 (lookup sp + word off) 8 = readLE a.mem (lookup sp + word off) 8 :=
    kept.read (hold off fits)
  have data2 := data1.afterCall env.frame fun x mem => kept x (.inl (.inl (.inl mem)))
  obtain ⟨c, reach, fetchCall, asked, data3⟩ := look.calls data2 env src free engine array fetch
    read write sp2 g2 ⟨(keep 136 (by decide)).trans (spill.tx.trans (a10.trans first.1)),
      (keep 144 (by decide)).trans (spill.index.trans (a11.trans first.2)),
      (keep 152 (by decide)).trans (spill.itab.trans itab),
      (keep 160 (by decide)).trans (spill.data.trans self)⟩
  have via : ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 27) n (r2 10)
      ⟨btcdRV64NewEngineBase + 1550, rs, heap⟩ ⟨btcdRV64FetchInputPrevOutBase + 86, r2, m2⟩ :=
    ⟨a, _, go.trans ask, call, answer, back, rfl, storage, .refl⟩
  obtain ⟨⟨pc, r4, m4⟩, answer', back', result⟩ := outputs _ _ via c reach fetchCall
  have kept' := back'.2.2.2
  dsimp only at kept' result
  have sp4 : r4 2 = lookup sp := back'.2.1.trans fetchCall.stack
  have g4 : r4 27 = r 27 := back'.2.2.1.trans fetchCall.thread
  have pc4 : pc = btcdRV64FetchInputPrevOutBase + 286 := back'.1.trans fetchCall.link
  subst pc4
  have keep' (off : Nat) (fits : off + 8 ≤ 8 ∨ 96 ≤ off ∧ off + 8 ≤ 168) :
      readLE m4 (lookup sp + word off) 8 = readLE c.mem (lookup sp + word off) 8 :=
    kept'.read ((hold off fits).mono fun _ => .inl)
  have data4 := data3.afterCall env.frame fun x mem => kept' x (.inl (.inl (.inl (.inl mem))))
  have code4 := fetch.after data4.kept
  have ready4 := env.after data4.kept
  have zero : lookup sp + word 0 = lookup sp := BitVec.add_zero _
  have link4 : readLE m4 (lookup sp) 8 = btcdRV64NewEngineBase + 1642 := by
    have h0 := keep' 0 (by decide)
    have h1 := keep 0 (by decide)
    rw [zero] at h0 h1
    exact h0.trans (asked.saved.1.trans (h1.trans (spill.link.trans link)))
  have few := look.few
  have inside := look.inside
  have off := slot (r 14)
  have miss {a : Word} {k : Nat} (span : Span (duringLookup live sp vm pair main alt) a k) :
      DisjointRead (r2 10 + r 14 <<< 3) 8 a k := entry_apart storage inside span
  have old {a : Word} {k : Nat} (span : Span live a k) :
      Span (duringLookup live sp vm pair main alt) a k :=
    span.mono fun _ mem => .inl (.inl (.inl (.inl (.inl mem))))
  have lined : (r2 10 + r 14 <<< 3).toNat % 8 = 0 := by
    have := storage.2.2.1
    rw [off, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have low : (lookup sp).toNat % 8 = 0 := by
    have := env.aligned
    unfold lookup
    rw [BitVec.toNat_add, show (-128 : Word).toNat = 2 ^ 64 - 128 from by decide]
    omega
  obtain ⟨before, ⟨pc, r5, m5⟩, body, _, last, pc5, sp5, g5, a10', a11', a12', mem5⟩ :=
    FetchPrevOut.stores (r := r4) (q := r2 10) (off := r 14 <<< 3) (n := n)
      (link := btcdRV64NewEngineBase + 1642) code4.1 code4.2.1 read low sp4
      ((keep' 120 (by decide)).trans asked.table) ((keep' 112 (by decide)).trans asked.offset)
      ((keep' 96 (by decide)).trans (asked.saved.2.trans ((keep 96 (by decide)).trans spill.count)))
      link4 (by decide) env.flag ready4.disabled ⟨lined, entry_span storage.2.1 inside⟩
      (miss (old code4.2.2.1))
      ⟨by simpa only [zero] using miss (hold 0 (by decide)), miss (hold 96 (by decide))⟩
  dsimp only at pc5 sp5 g5 a10' a11' a12' mem5
  subst pc5 mem5
  have data5 := data4.afterCall (out := storeLE 8 m4 (r2 10 + r 14 <<< 3) (r4 10)) env.frame
    fun x mem => by
      have one : Span (duringLookup live sp vm pair main alt) x 1 :=
        ⟨by have := x.isLt; omega, fun i lt => by
          obtain rfl : i = 0 := by omega
          simpa using .inl (.inl (.inl mem))⟩
      have eq := (miss one).read_store m4 (r4 10)
      rw [readByte, readByte] at eq
      simpa using congrArg (BitVec.truncate 8) eq
  have loaded := env.after data5.kept
  rw [base] at sp5
  obtain ⟨last', t, trace, ret, stop, pc, sp', g', mem, dst, nil, nil'⟩ :=
    leaveFetch loaded.engine.1 loaded.engine.2.1 (data5.engine.apart loaded.engine.2.2.1)
      data5.engine.2.1 data5.engine.2.2.1 env.read env.aligned sp5 data5.vmSlot
      (by simpa using data5.saved.link) even
      (by simpa using data5.engine.2.2.2.field 0 8 (by decide))
      env.flag loaded.disabled (data5.engine.apart env.protectedFlag) ⟨a10', a11', a12'⟩
  refine ⟨r2 10, _, via, last', t, ⟨c, _, reach, fetchCall, answer', back', result,
    (body.tail last).trans trace⟩, ret, stop, ⟨pc, sp'.trans stack.symm, g'.trans (g5.trans g4),
    dst, data5.engine.1.1, nil, nil', firstStack, second, ?_⟩, ?_⟩
  · rw [mem]
    exact data5.written (withOutputs_framed _ _ _ _ _) (data5.bytes.withOutputs _ _ _)
  have own : Span (duringLookup live sp vm pair main alt) vm 440 :=
    (Allocated.protectedSpan data5.engine).mono fun _ mem => .inl (.inl (.inl (.inl mem)))
  rw [mem, withOutputs_framed _ _ _ _ _ _ _ (miss own).flip, readLE_store64, result]

end BtcLean.Impl.ISA.RV64.NewEngine
