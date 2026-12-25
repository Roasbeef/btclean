import BtcLean.Impl.ISA.X86.EngineLookupCall
import BtcLean.Impl.ISA.X86.FetchPrevOutStore

/-!
  # x86-64 NewEngine with a fetcher for the spent output

  The caller passes a hash cache and a fetcher. For a witness program the
  constructor looks up the output that the signed input spends.

  Checked claims:
  * The constructor calls the allocator once and the fetcher once, and returns
    the engine with a nil error.
  * The engine holds a table with one entry for each input. The entry of the
    signed input is the answer of the fetcher.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded roots withObject withOutputs
  withOutputs_framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Impl.ISA.X86.FetchPrevOut (Held GivesTable GivesOutput ViaTable ViaFetch)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m model : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs vm pair script len cap main alt : Word}
  {n rows row itab obj method out : Word} {s : State}

/-- What the outside calls of the lookup must keep: the live bytes, the engine,
the script array, both stacks and the frame of the lookup. -/
def duringLookup (live : Word → Prop) (sp vm pair main alt : Word) (x : Word) : Prop :=
  withObject (withObject (roots live vm pair) main (24 * 1003)) alt (24 * 1000) x ∨
    Held (lookup sp) x

/-- The bytes of the frame that stay. -/
theorem held_span {low : Word} {off k : Nat} (room : low.toNat + 160 ≤ 2 ^ 64)
    (fits : 96 ≤ off ∧ off + k ≤ 160) : Span (Held low) (low + word off) k := by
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
theorem ReadyToLook.finishLookup
    (h : ReadyToLook model p live sp fs vm pair m r script len cap main alt s)
    (look : LookupInput p live sp m r n rows row itab obj method)
    (program : readLE model (vm + 392) 8 ≠ 0) (cache : r 10 ≠ 0)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (src : Transaction p live sp (r 7)) (free : StackClearAt true live sp)
    (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (fetch : Loaded live sp m btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut
      (UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size))
    (read : UserSpan p.readable (lookup sp) 160) (write : UserSpan p.writable (lookup sp) 160)
    (guard : UserSpan p.readable (r 14 + 16) 8) (stable : Span live (r 14 + 16) 8)
    (apart : DisjointRead sp 296 (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (stack : r 4 = sp + 200) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (tables : GivesTable p (duringLookup live sp vm pair main alt) respond s (lookup sp) (r 14)
      fs n)
    (outputs : ∀ q u, ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 14)
        fs n q s u →
      GivesOutput p (withObject (duringLookup live sp vm pair main alt) q (8 * n.toNat)) respond m
        u (lookup sp) (r 14) fs method obj row out) :
    ∃ q u, ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 14) fs n q
        s u ∧
      ∃ before t, ViaFetch p (withObject (duringLookup live sp vm pair main alt) q (8 * n.toNat))
          respond m (lookup sp) (r 14) fs method obj row out u before ∧
        firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
        SuccessWith (withOutputs model vm q n n) p live sp fs vm pair m r script len cap main alt
          t ∧ readLE t.mem (q + r 6 <<< 3) 8 = out := by
  obtain ⟨_, rs, fl, heap, tls⟩ := s
  obtain ⟨⟨rfl, top, bp, thread, rfl, lo, hi, ptr, firstStack, second, data⟩, tx, index⟩ := h
  dsimp only at top bp thread lo hi ptr data tx index
  have image := (env.after data.kept).engine
  have saved := data.saved
  obtain ⟨_, ⟨_, args, fl₁, mem, tls⟩, go, rfl, top₁, base₁, tg₁, rfl, lo₁, hi₁, a1, a7, a0, a3,
      rfl⟩ :=
    callFetch (f := fl) image.1 image.2.1 data.engine.1.2.1 env.read env.write top ptr
      (by rw [data.bytes.read 392 8 (by decide)]; exact program)
      (fun zero => cache (saved.hashCache.symm.trans zero)) (saved.itab.trans look.fetcher.1)
      (saved.fetcher.trans look.fetcher.2)
  dsimp only at top₁ base₁ tg₁ lo₁ hi₁ a1 a7 a0 a3
  obtain ⟨_, a, ask, call, spill, data1⟩ := look.asks (f := fl₁) (fs := tls)
    (data.push (btcdAMD64NewEngineBase + 2217)) support src free engine array fetch read write guard
    stable apart room top₁ (tg₁.trans thread) ⟨lo₁.trans lo, hi₁.trans hi⟩ (a0.trans tx)
    (a3.trans index) a1
  obtain ⟨⟨_, r2, fl₂, m2, tls⟩, answer, back, storage⟩ := tables a (go.trans ask) call
  dsimp only at storage
  obtain ⟨pc₂, r4, r5, r14, fs₂, lo₂, hi₂, kept⟩ := back
  dsimp only at pc₂ r4 r5 r14 fs₂ lo₂ hi₂ kept
  subst fs₂
  rw [call.stack] at pc₂ r4
  obtain rfl := pc₂.trans call.link.2
  have wide : (lookup sp).toNat + 160 ≤ 2 ^ 64 := read.1
  have hold (off : Nat) (fits : 96 ≤ off ∧ off + 8 ≤ 160) :
      Span (duringLookup live sp vm pair main alt) (lookup sp + word off) 8 :=
    (held_span wide fits).mono fun _ => .inr
  have keep (off : Nat) (fits : 96 ≤ off ∧ off + 8 ≤ 160) :
      readLE m2 (lookup sp + word off) 8 = readLE a.mem (lookup sp + word off) 8 :=
    kept.read (hold off fits)
  have data2 := data1.afterCall env.frame fun x mem => kept x (.inl (.inl (.inl mem)))
  obtain ⟨_, c, reach, fetchCall, asked, data3⟩ := look.calls (f := fl₂) (fs := a.fsBase) data2 src
    free engine array fetch read write r4 (r5.trans call.base) (r14.trans call.thread)
    ⟨lo₂.trans call.zero.1, hi₂.trans call.zero.2⟩
    ⟨(keep 128 (by decide)).trans (spill.tx.trans (a0.trans tx)),
      (keep 136 (by decide)).trans (spill.index.trans (a3.trans index)),
      (keep 144 (by decide)).trans (spill.itab.trans a1),
      (keep 152 (by decide)).trans (spill.data.trans a7)⟩
  have via : ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 14) tls n
      (r2 0) ⟨btcdAMD64NewEngineBase + 2063, rs, fl, heap, tls⟩
      ⟨btcdAMD64FetchInputPrevOutBase + 125, r2, fl₂, m2, a.fsBase⟩ :=
    ⟨a, _, go.trans ask, call, answer, ⟨call.link.2.symm.trans (by rw [call.stack]), by
      rw [call.stack]; exact r4, r5, r14, rfl, lo₂, hi₂, kept⟩, rfl, storage, .refl⟩
  rw [call.segment] at fetchCall
  obtain ⟨⟨_, r3, fl₄, m4, _⟩, answer', back', result⟩ := outputs _ _ via c reach fetchCall
  have kept' := back'.2.2.2.2.2.2.2
  obtain ⟨pc₄, r4', r5', r14', rfl, lo₄, hi₄, -⟩ := id back'
  dsimp only at pc₄ r4' r5' r14' lo₄ hi₄ kept' result
  rw [fetchCall.stack] at pc₄ r4'
  obtain rfl := pc₄.trans fetchCall.link.2
  have keep' (off : Nat) (fits : 96 ≤ off ∧ off + 8 ≤ 160) :
      readLE m4 (lookup sp + word off) 8 = readLE c.mem (lookup sp + word off) 8 :=
    kept'.read ((hold off fits).mono fun _ => .inl)
  have data4 := data3.afterCall env.frame fun x mem => kept' x (.inl (.inl (.inl (.inl mem))))
  have code4 := fetch.after data4.kept
  have ready4 := env.after data4.kept
  have chain (off : Nat) (one : off ∈ [96, 112, 120, 136]) :
      readLE m4 (lookup sp + word off) 8 = readLE a.mem (lookup sp + word off) 8 := by
    have fits : 96 ≤ off ∧ off + 8 ≤ 160 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      omega
    exact (keep' off fits).trans ((asked.saved off one).trans (keep off fits))
  have link4 : readLE m4 (lookup sp + 120) 8 = btcdAMD64NewEngineBase + 2217 := by
    refine (chain 120 (by decide)).trans (spill.outer.trans ?_)
    rw [lookup_top]
    exact Scan.read_eight ..
  have few := look.few
  have inside := look.inside
  have miss {a : Word} {k : Nat} (span : Span (duringLookup live sp vm pair main alt) a k) :
      DisjointRead (r2 0 + r 6 <<< 3) 8 a k := entry_apart storage inside span
  have old {a : Word} {k : Nat} (span : Span live a k) :
      Span (duringLookup live sp vm pair main alt) a k :=
    span.mono fun _ mem => .inl (.inl (.inl (.inl (.inl mem))))
  obtain ⟨before, ⟨_, r5, fl₅, m5, _⟩, body, _, last, rfl, r4₅, r5₅, r14₅, rfl, lo₅, hi₅, a0', a3',
      a1', rfl⟩ :=
    FetchPrevOut.stores (r := r3) (f := fl₄) (q := r2 0) (idx := r 6) (n := n) (bp := sp + 192)
      (link := btcdAMD64NewEngineBase + 2217) code4.1 code4.2.1 read r4'
      ((keep' 104 (by decide)).trans asked.table)
      ((chain 136 (by decide)).trans (spill.index.trans (a3.trans index)))
      ((chain 96 (by decide)).trans spill.count)
      ((chain 112 (by decide)).trans (spill.base.trans (base₁.trans bp))) link4 (by decide) env.flag
      ready4.disabled (entry_span storage.2.1 inside) (miss (old code4.2.2.1))
      (fun off low fits => by
        simpa [word] using miss (hold off.toNat ⟨low, fits⟩))
  dsimp only at r4₅ r5₅ r14₅ lo₅ hi₅ a0' a3' a1' result
  have data5 := data4.afterCall (out := storeLE 8 m4 (r2 0 + r 6 <<< 3) (r3 0)) env.frame
    fun x mem => by
      have one : Span (duringLookup live sp vm pair main alt) x 1 :=
        ⟨by have := x.isLt; omega, fun i lt => by
          obtain rfl : i = 0 := by omega
          simpa using .inl (.inl (.inl mem))⟩
      have eq := (miss one).read_store m4 (r3 0)
      rw [readByte, readByte] at eq
      simpa using congrArg (BitVec.truncate 8) eq
  have loaded := env.after data5.kept
  have over : lookup sp + 128 = sp + 8 := by
    conv_rhs => rw [← lookup_top sp, BitVec.add_assoc]
    rfl
  obtain ⟨last', t, trace, ret, stop, pc, rsp, bp', g', segment, l, u, mem, dst, nil, nil'⟩ :=
    leaveFetch (f := fl₅) loaded.engine.1 loaded.engine.2.1 (data5.engine.apart loaded.engine.2.2.1)
      data5.engine.2.1 env.read (r4₅.trans over) data5.vmSlot data5.saved.bp
      (data5.saved.link.trans (congrArg (readLE m · 8) stack.symm)) canonical
      data5.engine.2.2.2 env.flag loaded.disabled (data5.engine.apart env.protectedFlag)
      ⟨a0', a3', a1'⟩
  refine ⟨r2 0, _, via, last', t, ⟨c, _, reach, fetchCall, answer', back', result,
    (body.tail last).trans trace⟩, ret, stop, ⟨pc, by rw [rsp, stack, BitVec.add_assoc]; rfl, bp',
    g'.trans (r14₅.trans (r14'.trans fetchCall.thread)), segment.trans fetchCall.segment,
    l.trans (lo₅.trans (lo₄.trans fetchCall.zero.1)),
    u.trans (hi₅.trans (hi₄.trans fetchCall.zero.2)), dst, data5.engine.1.1, nil, nil', firstStack,
    second, ?_⟩, ?_⟩
  · rw [mem]
    exact data5.written (withOutputs_framed _ _ _ _ _) (data5.bytes.withOutputs _ _ _)
  have own : Span (duringLookup live sp vm pair main alt) vm 440 :=
    data5.engine.protectedSpan.mono fun _ mem => .inl (.inl (.inl (.inl mem)))
  rw [mem, withOutputs_framed _ _ _ _ _ _ _ (miss own).flip, Scan.read_eight, result]

end BtcLean.Impl.ISA.X86.NewEngine
