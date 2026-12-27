import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Cover
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Inside
import BtcLean.Impl.ISA.RV64.Chain.Reject

/-!
  # The calls for the log inside `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `Inside.ask`, `Inside.tell`: a question to the log and a message.
  * `Inside.tellNamed`, `Inside.tellTwo`, `Inside.tellThree`: the messages with strings.
  * `Inside.printable`: the log can print a string.
  * `Inside.print`, `Inside.hashText`: a call that builds a string.
  * `Inside.drop`: a call that returns the block of a string.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p q : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a b c log : Word}
  {R : List (Word × Nat)} {d cost : Nat} {ts us vs : List Text} {t : Text} {r w : Nat → Word}
  {m heap : Memory} {shows : Nat → Prop}

/-- The stack below the frame, seen from the stack pointer inside the function. -/
private theorem deep_eq (r : Nat → Word) : r 2 - 544#64 - 16384#64 = r 2 - 16928#64 := by
  rw [BitVec.sub_sub]
  rfl

/-- The stack below the frame is in use. -/
theorem Inside.deepTaken (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) : H.Owned heap (r 2 - 16928#64) 16384 :=
  taken_part (h.texts.step.owned site.stackTaken) (show Part (deep r) (stackOf r) by region)

/-- There is room for more requests. -/
theorem Inside.room (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (e : Nat) (few : d + e ≤ cost) :
    ∃ k, H.room heap (k + e) :=
  h.texts.room site.room e few

/-- A call of `LogInstance`. -/
theorem Inside.ask (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 4 ≤ cost) (w1 : (w 1).toNat % 2 = 0)
    (w2 : w 2 = r 2 - 544#64) :
    Leads p lib ⟨LogCall.log.base, w, heap⟩
      (Handed H ⟨LogCall.log.base, w, heap⟩ [deep r] fun q out =>
        (Frozen p heap out → Inside p lib H cell x R (d + 4) ts r m out) ∧
          Copy heap out (r 12) (r 12) 72 ∧ q 10 = log) := by
  have stack := site.stack
  have low := deep_eq r
  refine (leads_log cover.log w1 (by rw [w2, low]; region) (by rw [w2, low]; exact h.deepTaken site)
    (h.room site 4 few)).mono ?_
  rintro t ⟨back, keeps, step, answer⟩
  rw [w2, low] at step keeps
  exact ⟨back, keeps, h.quiet site all step, h.state site step (by simp) (by
    simpa using by region), answer⟩

/-- A call that asks a question or writes a message. -/
theorem Inside.tell (h : Inside p lib H cell x R d ts r m heap) (f : LogCall)
    (quiet : f.builds = false) (site : Site p q lib H P genesis I x cell a c cost r m)
    (cover : Cover p lib H shows log c) (all : stackOf r ∈ R) (few : d + 4 ≤ cost)
    (arguments : f.Arguments p H log c w heap) (w1 : (w 1).toNat % 2 = 0)
    (w2 : w 2 = r 2 - 544#64) :
    Leads p lib ⟨f.base, w, heap⟩ (Handed H ⟨f.base, w, heap⟩ [deep r] fun _ out =>
      (Frozen p heap out → Inside p lib H cell x R (d + 4) ts r m out) ∧
        Copy heap out (r 12) (r 12) 72) := by
  have stack := site.stack
  have low := deep_eq r
  refine (leads_tell f quiet cover.log w1 (by rw [w2, low]; region)
    (by rw [w2, low]; exact h.deepTaken site) (h.room site 4 few) arguments).mono ?_
  rintro t ⟨back, keeps, step⟩
  rw [w2, low] at step keeps
  exact ⟨back, keeps, h.quiet site all step, h.state site step (by simp) (by
    simpa using by region)⟩

/-- The log can print a string. -/
theorem Inside.printable (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (mem : t ∈ ts)
    (small : t.size + 1 ≤ 2 ^ 20) (at_ : t.at_ = b) : Printable p H b heap := by
  have own := (site.slot (h.slots t mem)).1
  subst at_
  exact ⟨by region, _, _, small, h.texts.live t mem⟩

/-- A message with the name of the function and one string. -/
theorem Inside.tellNamed (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 4 ≤ cost) (mem : t ∈ ts)
    (small : t.size + 1 ≤ 2 ^ 20) (at_ : t.at_ = b) (names : Names w)
    (format : w 17 = 0x939aa8#64 ∨ w 17 = 0x939c40#64)
    (one : readLE heap (r 2 - 544#64) 8 = 0x937950#64)
    (two : readLE heap (r 2 - 536#64) 8 = b) (w1 : (w 1).toNat % 2 = 0)
    (w2 : w 2 = r 2 - 544#64) :
    Leads p lib ⟨LogCall.named.base, w, heap⟩
      (Handed H ⟨LogCall.named.base, w, heap⟩ [deep r] fun _ out =>
        (Frozen p heap out → Inside p lib H cell x R (d + 4) ts r m out) ∧
          Copy heap out (r 12) (r 12) 72) := by
  have stack := site.stack
  refine h.tell .named rfl site cover all few ⟨names, format, w2 ▸ by region, w2 ▸ one, ?_⟩ w1
    w2
  rw [w2, show r 2 - 544#64 + 8#64 = r 2 - 536#64 by bv_omega, two]
  exact h.printable site mem small at_

/-- A message with two strings. -/
theorem Inside.tellTwo {b' : Word} {s : Text} (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 4 ≤ cost) (mem : t ∈ ts) (mem' : s ∈ ts)
    (small : t.size + 1 ≤ 2 ^ 20) (small' : s.size + 1 ≤ 2 ^ 20) (at_ : t.at_ = b)
    (at' : s.at_ = b') (names : Names w) (format : w 17 = 0x939af8#64 ∨ w 17 = 0x939b38#64)
    (one : readLE heap (r 2 - 544#64) 8 = b) (two : readLE heap (r 2 - 536#64) 8 = b')
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 544#64) :
    Leads p lib ⟨LogCall.two.base, w, heap⟩
      (Handed H ⟨LogCall.two.base, w, heap⟩ [deep r] fun _ out =>
        (Frozen p heap out → Inside p lib H cell x R (d + 4) ts r m out) ∧
          Copy heap out (r 12) (r 12) 72) := by
  have stack := site.stack
  refine h.tell .two rfl site cover all few ⟨names, format, w2 ▸ by region, ?_, ?_⟩ w1 w2
  · rw [w2, one]
    exact h.printable site mem small at_
  · rw [w2, show r 2 - 544#64 + 8#64 = r 2 - 536#64 by bv_omega, two]
    exact h.printable site mem' small' at'

/-- A message with the name of the function and two strings. -/
theorem Inside.tellThree {b' : Word} {s : Text} (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 4 ≤ cost) (mem : t ∈ ts) (mem' : s ∈ ts)
    (small : t.size + 1 ≤ 2 ^ 20) (small' : s.size + 1 ≤ 2 ^ 20) (at_ : t.at_ = b)
    (at' : s.at_ = b') (names : Names w) (format : w 15 = 0x939ac8#64 ∨ w 15 = 0x939b70#64)
    (w16 : w 16 = b) (w17 : w 17 = b') (w1 : (w 1).toNat % 2 = 0)
    (w2 : w 2 = r 2 - 544#64) :
    Leads p lib ⟨LogCall.three.base, w, heap⟩
      (Handed H ⟨LogCall.three.base, w, heap⟩ [deep r] fun _ out =>
        (Frozen p heap out → Inside p lib H cell x R (d + 4) ts r m out) ∧
          Copy heap out (r 12) (r 12) 72) :=
  h.tell .three rfl site cover all few ⟨names, format, w16 ▸ h.printable site mem small at_,
    w17 ▸ h.printable site mem' small' at'⟩ w1 w2

/-- The place of a new string is on the stack. -/
private theorem place_in (site : Site p q lib H P genesis I x cell a c cost r m)
    (slot : b = r 2 - 184#64 ∨ b = r 2 - 152#64) : Slot r b ∧ Part (b, 32) (stackOf r) := by
  have stack := site.stack
  rcases slot with rfl | rfl
  · exact ⟨.inl rfl, by region⟩
  · exact ⟨.inr (.inl rfl), by region⟩

/-- A call that builds a string at `b`. -/
theorem Inside.print (h : Inside p lib H cell x R d ts r m heap) (f : LogCall)
    (builds : f.builds = true) (site : Site p q lib H P genesis I x cell a c cost r m)
    (cover : Cover p lib H shows log c) (all : stackOf r ∈ R) (few : d + 4 ≤ cost)
    (slot : b = r 2 - 184#64 ∨ b = r 2 - 152#64) (free : ∀ t ∈ ts, b ≠ t.at_)
    (arguments : f.Arguments p H log c w heap) (w1 : (w 1).toNat % 2 = 0)
    (w2 : w 2 = r 2 - 544#64) (w10 : w 10 = b) :
    Leads p lib ⟨f.base, w, heap⟩ (Handed H ⟨f.base, w, heap⟩ [(b, 32), deep r] fun _ out =>
      Copy heap out (r 12) (r 12) 72 ∧ Copy heap out (r 2 - 544#64) (r 2 - 544#64) 328 ∧
        ∃ t : Text, t.at_ = b ∧ t.size + 1 ≤ 2 ^ 20 ∧
        (Frozen p heap out → Inside p lib H cell x R (d + 4) (t :: ts) r m out)) := by
  have stack := site.stack
  have low := deep_eq r
  obtain ⟨mine, part⟩ := place_in site slot
  obtain ⟨own, taken, gap⟩ := site.slot mine
  have clear : Apart (b, 32) (spare r) := by rcases slot with rfl | rfl <;> region
  refine (leads_print f builds cover.log w1 (by rw [w2, low]; region)
    (by rw [w2, low]; exact h.deepTaken site) (h.room site 4 few) arguments (w10 ▸ own)
    (w10 ▸ h.texts.step.owned taken) (by rwa [w2, low, w10])).mono ?_
  rintro t ⟨back, keeps, step, n, bs, small, string, new⟩
  rw [w2, low, w10] at step keeps
  rw [w10] at string
  exact ⟨back, keeps, h.state site step (by simp) (by simpa using ⟨part, by region⟩),
    h.spareCopy site step (by simp) (by simpa using ⟨clear, by region⟩), ⟨b, n, bs⟩, rfl,
    small, fun same => h.push site all slot free step same string new⟩

/-- A call of `uint256::ToString`. -/
theorem Inside.hashText {a' : Word} (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a' c cost r m)
    (cover : Cover p lib H shows log c) (all : stackOf r ∈ R) (few : d + 4 ≤ cost)
    (slot : b = r 2 - 184#64 ∨ b = r 2 - 152#64) (free : ∀ t ∈ ts, b ≠ t.at_)
    (shown : Shown p.readable 1 (a, 32)) (w1 : (w 1).toNat % 2 = 0)
    (w2 : w 2 = r 2 - 544#64) (w10 : w 10 = b) (w11 : w 11 = a) :
    Leads p lib ⟨Maker.hash.base, w, heap⟩
      (Handed H ⟨Maker.hash.base, w, heap⟩ [(b, 32), deep r] fun _ out =>
        Copy heap out (r 12) (r 12) 72 ∧ Copy heap out (r 2 - 544#64) (r 2 - 544#64) 328 ∧
        ∃ t : Text, t.at_ = b ∧ t.size + 1 ≤ 2 ^ 20 ∧
          (Frozen p heap out → Inside p lib H cell x R (d + 4) (t :: ts) r m out)) := by
  have stack := site.stack
  have low := deep_eq r
  obtain ⟨mine, part⟩ := place_in site slot
  obtain ⟨own, taken, gap⟩ := site.slot mine
  have clear : Apart (b, 32) (spare r) := by rcases slot with rfl | rfl <;> region
  have shown' : Shown p.readable 1 (w 11, 32) := by rwa [w11]
  refine (leads_maker .hash cover.makers w1 (by rw [w2, low]; region)
    ⟨w10 ▸ own, w10 ▸ h.texts.step.owned taken, by rw [w2, low]; exact h.deepTaken site,
      by rwa [w2, low, w10], shown', h.room site 4 few⟩).mono ?_
  rintro t ⟨back, keeps, step, n, bs, small, string, new⟩
  rw [w2, low, w10] at step keeps
  rw [w10] at string
  exact ⟨back, keeps, h.state site step (by simp) (by simpa using ⟨part, by region⟩),
    h.spareCopy site step (by simp) (by simpa using ⟨clear, by region⟩), ⟨b, n, bs⟩, rfl,
    by dsimp only; omega, fun same => h.push site all slot free step same string new⟩

/-- A call that returns the block of the string at `b`. -/
theorem Inside.drop (h : Inside p lib H cell x R d (us ++ t :: vs) r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m)
    (cover : Cover p lib H shows log c) (all : stackOf r ∈ R) (at_ : t.at_ = b)
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 544#64) (w10 : w 10 = b) :
    Leads p lib ⟨coreRV64StringDisposeBase, w, heap⟩
      (Handed H ⟨coreRV64StringDisposeBase, w, heap⟩ (t.blocks ++ [deep r]) fun _ out =>
        (Frozen p heap out → Inside p lib H cell x R d (us ++ vs) r m out) ∧
          Copy heap out (r 12) (r 12) 72) := by
  have stack := site.stack
  have low : r 2 - 544#64 - 4272#64 = r 2 - 4816#64 := by
    rw [BitVec.sub_sub]
    rfl
  have mine : Slot r b := at_ ▸ h.slots t (by simp)
  obtain ⟨own, _, gap⟩ := site.slot mine
  have part : Part (below (r 2 - 544#64)) (deep r) := by
    rw [below, low]
    region
  refine (h.texts.dispose (cell := cell) (by simp) at_ h.frame.host h.frame.code.checks.text
    cover.header.heaps (by rw [low]; region) (by
      rw [low]
      exact taken_part site.stackTaken (by region)) own (gap.mono part) w1 w2 w10).mono ?_
  rintro s ⟨back, keeps, step⟩
  have step := step.parts (T := [deep r]) (by simpa using part)
  exact ⟨back, step.keeps, h.pop site all step, h.state site step (h.texts.new t (by simp)) (by
    simpa using by region)⟩

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
