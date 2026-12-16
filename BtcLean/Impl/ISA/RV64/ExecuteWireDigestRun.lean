import BtcLean.Impl.ISA.RV64.ExecuteWireDigestNext

/-!
  # The complete RV64 signing digest loop

  Checked claims:
  * Four groups advance the prefix to all 32 bytes on both register pairs.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.Tokenizer

variable {site src dst g : Word} {i : Nat}

/-- The two register assignments have the same checked transfer
and increment properties on their respective 72-byte sites. -/
structure DigestMoves (site : Word) (code : Array (BitVec 8)) (rs rd : Nat) : Prop where
  /-- The eight signed loads retain their full low bytes. -/
  eight : ∀ {p : Permissions} {m : Memory} {r : Nat → Word},
    Mapped site code m → TextAccess p site code.size →
    DisjointRead (r rd) 8 site code.size →
    Span p.readable (r rs) 8 → Span p.writable (r rd) 8 →
    DisjointRead (r rd) 8 (r rs) 8 →
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = site + 64 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ t.regs rs = r rs ∧ t.regs rd = r rd ∧
      Prefix m t.mem (r rs) (r rd) 8 8)
  /-- The measured end pointer controls both increments and the back edge. -/
  step : ∀ {p : Permissions} {m : Memory} {r : Nat → Word} {src dst : Word} {i : Nat},
    Mapped site code m → TextAccess p site code.size →
    i < 4 → r 6 = src + word 32 → r rs = src + word (8 * i) → r rd = dst + word (8 * i) →
    CheckedArrives p ⟨site + 64, r, m⟩ (fun t =>
      t.pc = (if i + 1 < 4 then site else site + 72) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 6 = r 6 ∧
      t.regs rs = src + word (8 * (i + 1)) ∧ t.regs rd = dst + word (8 * (i + 1)) ∧
      t.mem = m)

variable {code : Array (BitVec 8)} {rs rd : Nat}

/-- A live digest loop carries the prefix copied at all previous cursors. -/
def DigestCursor (site sp g src dst : Word) (rs rd : Nat) (m : Memory)
    (i : Nat) (s : State) : Prop :=
  s.pc = (if i < 4 then site else site + 72) ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 6 = src + word 32 ∧
  s.regs rs = src + word (8 * i) ∧ s.regs rd = dst + word (8 * i) ∧
  Prefix m s.mem src dst 32 (8 * i)

/-- One measured iteration extends the copy by exactly eight bytes
and reaches the next iteration or the start of the return path. -/
theorem DigestMoves.advance {s : State} (moves : DigestMoves site code rs rd)
    (point : DigestCursor site sp g src dst rs rd m i s) (below : i < 4)
    (mapped : Mapped site code m) (ex : TextAccess p site code.size)
    (safe : DisjointRead dst 32 site code.size)
    (read : Span p.readable src 32) (write : Span p.writable dst 32)
    (gap : DisjointRead dst 32 src 32) :
    CheckedArrives p s (DigestCursor site sp g src dst rs rd m (i + 1)) := by
  obtain ⟨pc, top, thread, endAt, ptr, dest, prior⟩ := point
  rw [ite_eq_left below] at pc
  have fit : 8 * i + 8 ≤ 32 := by omega
  obtain ⟨v, trace, next, vs, vg, ve, vp, vd, copied⟩ :=
    moves.eight (r := s.regs) (prior.1.mapped safe mapped) ex
      (by rw [dest]; exact safe.storeField (8 * i) 8 fit)
      (by rw [ptr]; exact read.field (8 * i) 8 fit)
      (by rw [dest]; exact write.field (8 * i) 8 fit)
      (by rw [ptr, dest]; exact (gap.storeField (8 * i) 8 fit).field (8 * i) 8 fit)
  rw [show site + 0 = site from BitVec.add_zero site, ← pc] at trace
  rw [ptr, dest] at copied
  have progress := appendEight prior fit gap copied
  obtain ⟨t, update, after, a, b, c, d, e, mem⟩ :=
    moves.step (r := v.regs) (progress.1.mapped safe mapped) ex below
      (ve.trans endAt) (vp.trans ptr) (vd.trans dest)
  rw [← next] at update
  refine ⟨t, trace.trans update, after, a.trans (vs.trans top), b.trans (vg.trans thread),
    c.trans (ve.trans endAt), d, e, ?_⟩
  rw [mem, Nat.mul_succ]
  exact progress

/-- With the actual end pointer, the fourth group leaves the complete
incoming digest at the destination, preserving every disjoint read. -/
theorem DigestMoves.run {s : State} (moves : DigestMoves site code rs rd)
    (mapped : Mapped site code s.mem) (ex : TextAccess p site code.size)
    (safe : DisjointRead dst 32 site code.size)
    (read : Span p.readable src 32) (write : Span p.writable dst 32)
    (gap : DisjointRead dst 32 src 32)
    (pc : s.pc = site) (stop : s.regs 6 = src + word 32)
    (ptr : s.regs rs = src) (dest : s.regs rd = dst) :
    CheckedArrives p s (fun t => t.pc = site + 72 ∧
      t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧ Prefix s.mem t.mem src dst 32 32) := by
  have initial : DigestCursor site (s.regs 2) (s.regs 27) src dst rs rd s.mem 0 s := by
    refine ⟨pc, rfl, rfl, stop, ?_, ?_, Core.Copy.start⟩ <;> simp [word, ptr, dest]
  obtain ⟨t, trace, after, top, thread, _, _, _, copied⟩ :=
    Core.Copy.run (n := 4) (rel := CheckedStep p) _ s initial
      (fun _ hi _ state => moves.advance state hi mapped ex safe read write gap)
  exact ⟨t, trace, after, top, thread, copied⟩

end BtcLean.Impl.ISA.RV64.Execute
