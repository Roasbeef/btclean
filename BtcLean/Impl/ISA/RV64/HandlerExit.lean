import BtcLean.Impl.ISA.RV64.HandlerBox
import BtcLean.Impl.ISA.RV64.HandlerCall

/-!
  # The ways out of an opcode function on RV64

  An opcode function ends with a type word in register 10. The word is zero for
  nil. Before it returns an error that it makes itself, it writes the three
  words of a script error to its frame and converts them to an interface.

  Checked claims:
  * Code that keeps the memory and the stack pointer may run before either way
    out.
  * If the code writes such an error and returns it, then the function returns
    an error, and it changed only its frame and the heap.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Segwit (puts covers)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code at a state closes the frame of `size` bytes at `f` and returns to
`link`. The type word of the error in register 10 meets the condition. -/
def Leaves (p : Permissions) (f : Word) (size : Nat) (link : Word) (result : Word → Prop)
    (s : State) : Prop :=
  CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = f + word size ∧ t.regs 27 = s.regs 27 ∧
    result (t.regs 10) ∧ t.mem = s.mem

/-- The code at a state writes a script error at offset `off` of the frame and
asks for its conversion. The conversion returns to one of the offsets `exits` of
the function at `base`. -/
def Refuses (p : Permissions) (base : Word) (exits : List Nat) (off : Nat) (s : State) : Prop :=
  ∃ (kind text len : Word) (e : Nat), e ∈ exits ∧ CheckedArrives p s fun t =>
    t.pc = btcdRV64ConvTTrampolineBase ∧ t.regs 1 = base + word e ∧ t.regs 2 = s.regs 2 ∧
      t.regs 27 = s.regs 27 ∧ t.regs 10 = btcdRV64ScriptErrorTypeBase ∧
      t.regs 11 = s.regs 2 + word off ∧
      t.mem = puts s.mem (s.regs 2) [(off, 8, kind), (off + 8, 8, text), (off + 16, 8, len)]

/-- Code that only moves registers may run before the function returns. -/
theorem Leaves.after {p : Permissions} {f link : Word} {size : Nat} {result : Word → Prop}
    {s : State} (h : CheckedArrives p s fun t => t.regs 27 = s.regs 27 ∧ t.mem = s.mem ∧
      Leaves p f size link result t) : Leaves p f size link result s := by
  obtain ⟨t, path, g, mem, u, more, pc, sp, g', value, mem'⟩ := h
  exact ⟨u, path.trans more, pc, sp, g'.trans g, value, mem'.trans mem⟩

/-- It may also run before the function makes an error. -/
theorem Refuses.after {p : Permissions} {base : Word} {exits : List Nat} {off : Nat} {s : State}
    (h : CheckedArrives p s fun t => t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧
      t.mem = s.mem ∧ Refuses p base exits off t) : Refuses p base exits off s := by
  obtain ⟨t, path, sp, g, mem, kind, text, len, e, exit, u, more, pc, back, sp', g', type, value,
    mem'⟩ := h
  exact ⟨kind, text, len, e, exit, u, path.trans more, pc, back, sp'.trans sp, g'.trans g, type,
    by rw [value, sp], by rw [mem', mem, sp]⟩

variable {G : Ground} {lib : Library} {out : State → Prop} {m first : Memory} {r : Nat → Word}
  {pc f base link : Word} {d size args cost off : Nat} {rs : List (Word × Nat)}
  {l : List (Nat × Word)} {exits : List Nat}

/-- The function makes an error and returns it. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.refuse (b : Body G f d size args rs first cost l m)
    (code : BoxCode G lib) (stack : r 2 = f) (thread : r 27 = G.g)
    (run : Refuses G.p base exits off ⟨pc, r, m⟩)
    (even : ∀ e ∈ exits, (base + word e) &&& ~~~1 = base + word e)
    (lined : off % 8 = 0) (inside : off + 24 ≤ size) (few : args ≤ 40) (small : size ≤ 4096)
    (avoid : Avoids l 8 16 (size + 48) = true)
    (clear : ∀ r ∈ l, r.1 + 8 ≤ off ∨ off + 24 ≤ r.1) (room : cost + G.H.charge 24 ≤ G.H.room first)
    (leave : ∀ e ∈ exits, ∀ (q : Nat → Word) (heap : Memory), q 2 = f → q 27 = G.g →
      Body G f d size args rs first (cost + G.H.charge 24) l heap →
      Leaves G.p f size link (· ≠ 0) ⟨base + word e, q, heap⟩)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f + word size → t.regs 27 = G.g →
      Body G f d size args rs first (cost + G.H.charge 24) l t.mem → t.regs 10 ≠ 0 →
      Served G.p lib out t) : Served G.p lib out ⟨pc, r, m⟩ := by
  obtain ⟨kind, text, len, e, exit, run⟩ := run
  dsimp only at run
  rw [stack] at run
  refine .block run fun ⟨_, r1, m1⟩ ⟨pc1, back, sp1, g1, type, value, mem1⟩ => ?_
  dsimp only at pc1 back sp1 g1 type value mem1
  subst pc1
  have cover : covers [(0, size), (size + 8, args)]
      [(off, 8, kind), (off + 8, 8, text), (off + 16, 8, len)] = true := by
    simp only [covers, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true,
      Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
    omega
  have b1 : Body G f d size args rs first cost l m1 := by
    rw [mem1]
    refine { b.puts (q := []) few cover rfl with words := fun r mem => ?_ }
    have inner : r.1 + 8 ≤ size + 48 := by
      simp only [Avoids, List.all_eq_true, Bool.and_eq_true, Nat.ble_eq] at avoid
      exact (avoid r mem).2
    have gap := clear r mem
    have skip {q : Memory} {o : Nat} {w : Word} (low : off ≤ o) (high : o + 8 ≤ off + 24) :
        readLE (storeLE 8 q (f + word o) w) (f + word r.1) 8 = readLE q (f + word r.1) 8 :=
      (Segwit.gap_disjoint (b := o) (k := 8) (c := r.1) (n := 8) (by omega) (by omega)
        (by omega)).read_store _ _
    exact ((skip (by omega) (by omega)).trans ((skip (by omega) (by omega)).trans
      (skip (by omega) (by omega)))).trans (b.words r mem)
  refine b1.box code back (even e exit) sp1 type value lined (by omega) avoid (by omega) small
    room fun ⟨_, r2, m2⟩ pc2 sp2 g2 b2 _ => ?_
  dsimp only at pc2 sp2 g2 b2
  subst pc2
  have g3 : r2 27 = G.g := g2.trans (g1.trans thread)
  exact .block (leave e exit r2 m2 sp2 g3 b2) fun t ⟨pc, sp, g, bad, mem⟩ =>
    k t pc sp (g.trans g3) (mem ▸ b2) bad

end BtcLean.Impl.ISA.RV64
