import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Inside
import BtcLean.Impl.ISA.X86.Chain.StringDispose

/-!
  # The calls for the log inside `AcceptBlockHeader` of Core on x86-64

  A call pushes the return address and some arguments below the frame. The theorems speak of
  the memory `heap` before these stores.

  Checked claims:
  * `Inside.ask`, `Inside.tell`: a question to the log and a message.
  * `Inside.tellNamed`, `Inside.tellOne`, `Inside.tellTwo`, `Inside.tellThree`: the messages
    with strings.
  * `Inside.printable`: the log can print a string.
  * `Inside.print`, `Inside.hashText`: a call that builds a string.
  * `Inside.drop`: a call that returns the block of a string.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (HeaderIndex Maker Since Text changes_frozen copy_trans taken_part)
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (LogCall Printable)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p q : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a b c log : Word}
  {R : List (Word × Nat)} {d cost : Nat} {ts us vs : List Text} {t : Text} {r w : Nat → Word}
  {m heap old : Memory} {shows : Nat → Prop} {g : Flags}

/-- The facts survive stores below the frame. -/
theorem Inside.pushed (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
    (push : Changes [deep r] heap old) : Inside p H fs x R d ts r m old ∧
      Copy heap old (r 2) (r 2) 72 ∧ Copy heap old (r 4 - 232#64) (r 4 - 232#64) 64 := by
  have stack := site.stack
  have step : Since H [] [deep r] 0 heap old := .changes push (by
    simpa using taken_part (h.texts.step.owned site.stackTaken) (by region))
  exact ⟨h.quiet site all step (changes_frozen push (by simpa using by region)),
    h.state site step (by simp) (by simpa using by region),
    h.locals site step (by simp) (by simpa using by region)⟩

/-- There is room for more requests. -/
theorem Inside.room (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (e : Nat) (few : d + e ≤ cost) :
    ∃ k, H.room heap (k + e) :=
  h.texts.room site.room e few

section
variable (h : Inside p H fs x R d ts r m heap) (site : Site p q lib H P genesis I x fs a c cost r m)
  (cover : Cover p lib H shows log c) (all : stackOf r ∈ R)
  (push : Changes [deep r] heap old) (link : Canonical (readLE old (w 4) 8)) (df : Forward w)

include h site cover all push link df

section
variable (few : d + 4 ≤ cost)
  (stack : Owned (reads p) (writes p) 16 (w 4 - 16392#64, 16392))
  (top : Shown (reads p) 8 (w 4, 8)) (part : Part (w 4 - 16384#64, 16392) (deep r))

include few stack top part

/-- A call of `LogInstance`. -/
theorem Inside.ask :
    Leads p lib ⟨base .log, w, g, old, fs⟩
      (Handed H ⟨base .log, w, g, old, fs⟩ [deep r] fun q out =>
        (Frozen (user p) old out → Inside p H fs x R (d + 4) ts r m out) ∧ q 0 = log ∧
          Copy heap out (r 2) (r 2) 72 ∧ Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64) := by
  obtain ⟨h, state, locals⟩ := h.pushed site all push
  have low : Part (w 4 - 16384#64, 16384) (deep r) := .trans (.head (by decide)) part
  have taken := h.texts.step.owned site.stackTaken
  refine (leads_log cover.log link df stack top
    (taken_part taken (low.trans (show Part (deep r) (wholeOf r) by region)))
    (h.room site 4 few)).mono ?_
  rintro t ⟨back, _, step, answer⟩
  have step := step.parts (T := [deep r]) (by simpa using low)
  exact ⟨back, step.keeps, h.quiet site all step, answer,
    copy_trans (h.state site step (by simp) (by simpa using by region)) state,
    copy_trans (h.locals site step (by simp) (by simpa using by region)) locals⟩

/-- A call that asks a question or writes a message. -/
theorem Inside.tell (f : LogCall) (quiet : f.builds = false)
    (arguments : Arguments p H log c w old f) :
    Leads p lib ⟨base f, w, g, old, fs⟩
      (Handed H ⟨base f, w, g, old, fs⟩ [deep r] fun _ out =>
        (Frozen (user p) old out → Inside p H fs x R (d + 4) ts r m out) ∧
          Copy heap out (r 2) (r 2) 72 ∧ Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64) := by
  obtain ⟨h, state, locals⟩ := h.pushed site all push
  have low : Part (w 4 - 16384#64, 16384) (deep r) := .trans (.head (by decide)) part
  have taken := h.texts.step.owned site.stackTaken
  refine (leads_tell cover.log link df stack top f quiet
    (taken_part taken (low.trans (show Part (deep r) (wholeOf r) by region)))
    (h.room site 4 few) arguments).mono ?_
  rintro t ⟨back, _, step⟩
  have step := step.parts (T := [deep r]) (by simpa using low)
  exact ⟨back, step.keeps, h.quiet site all step,
    copy_trans (h.state site step (by simp) (by simpa using by region)) state,
    copy_trans (h.locals site step (by simp) (by simpa using by region)) locals⟩

variable (slot : b = r 4 - 104#64 ∨ b = r 4 - 136#64) (free : ∀ t ∈ ts, b ≠ t.at_)
  (w7 : w 7 = b)

include slot free w7

/-- A call that builds a string at `b`. -/
theorem Inside.print (f : LogCall) (builds : f.builds = true)
    (arguments : Arguments p H log c w old f) :
    Leads p lib ⟨base f, w, g, old, fs⟩
      (Handed H ⟨base f, w, g, old, fs⟩ [(b, 32), deep r] fun _ out =>
        Copy heap out (r 2) (r 2) 72 ∧ Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64 ∧
          ∃ t : Text, t.at_ = b ∧ t.size + 1 ≤ 2 ^ 20 ∧
            (Frozen (user p) old out → Inside p H fs x R (d + 4) (t :: ts) r m out)) := by
  obtain ⟨h, state, locals⟩ := h.pushed site all push
  have low : Part (w 4 - 16384#64, 16384) (deep r) := .trans (.head (by decide)) part
  have taken := h.texts.step.owned site.stackTaken
  have mine : Slot r b := slot.imp_right .inl
  have inside : Part (b, 32) (stackOf r) ∧ Apart (b, 32) (r 4 - 232#64, 64) := by
    rcases slot with rfl | rfl <;> exact ⟨by region, by region⟩
  obtain ⟨own, used, gap⟩ := site.slot mine
  subst w7
  refine (leads_print cover.log link df stack top f builds
    (taken_part taken (low.trans (show Part (deep r) (wholeOf r) by region)))
    (h.room site 4 few) arguments own (h.texts.step.owned used) (gap.mono low)).mono ?_
  rintro t ⟨back, _, step, n, bs, small, string, new⟩
  have step := step.parts (T := [(w 7, 32), deep r]) (by simpa using ⟨.inl .refl, .inr low⟩)
  exact ⟨back, step.keeps,
    copy_trans (h.state site step (by simp) (by simpa using ⟨inside.1, by region⟩)) state,
    copy_trans (h.locals site step (by simp) (by simpa using ⟨inside.2, by region⟩)) locals,
    ⟨_, n, bs⟩, rfl, small, fun same => h.push site all slot free step same string new⟩

/-- A call of `uint256::ToString`. -/
theorem Inside.hashText (shown : Shown (reads p) 1 (w 6, 32)) :
    Leads p lib ⟨makerBase .hash, w, g, old, fs⟩
      (Handed H ⟨makerBase .hash, w, g, old, fs⟩ [(b, 32), deep r] fun _ out =>
        Copy heap out (r 2) (r 2) 72 ∧ Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64 ∧
          ∃ t : Text, t.at_ = b ∧ t.size + 1 ≤ 2 ^ 20 ∧
            (Frozen (user p) old out → Inside p H fs x R (d + 4) (t :: ts) r m out)) := by
  obtain ⟨h, state, locals⟩ := h.pushed site all push
  have low : Part (w 4 - 16384#64, 16384) (deep r) := .trans (.head (by decide)) part
  have taken := h.texts.step.owned site.stackTaken
  have mine : Slot r b := slot.imp_right .inl
  have inside : Part (b, 32) (stackOf r) ∧ Apart (b, 32) (r 4 - 232#64, 64) := by
    rcases slot with rfl | rfl <;> exact ⟨by region, by region⟩
  obtain ⟨own, used, gap⟩ := site.slot mine
  subst w7
  refine (leads_maker .hash cover.makers link df stack top
    ⟨own, h.texts.step.owned used, taken_part taken (low.trans
      (show Part (deep r) (wholeOf r) by region)), gap.mono low, shown, h.room site 4 few⟩).mono ?_
  rintro t ⟨back, _, step, n, bs, small, string, new⟩
  have step := step.parts (T := [(w 7, 32), deep r]) (by simpa using ⟨.inl .refl, .inr low⟩)
  exact ⟨back, step.keeps,
    copy_trans (h.state site step (by simp) (by simpa using ⟨inside.1, by region⟩)) state,
    copy_trans (h.locals site step (by simp) (by simpa using ⟨inside.2, by region⟩)) locals,
    ⟨_, n, bs⟩, rfl, by dsimp only; omega,
    fun same => h.push site all slot free step same string new⟩

end

end

/-- The log can print a string. -/
theorem Inside.printable (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (mem : t ∈ ts)
    (small : t.size + 1 ≤ 2 ^ 20) (at_ : t.at_ = b) : Printable (user p) H b heap := by
  have own := (site.slot (h.slots t mem)).1
  subst at_
  exact ⟨own.toShown, _, _, small, h.texts.live t mem⟩

/-- A message with the name of the function and one string. -/
theorem Inside.tellNamed (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (push : Changes [deep r] heap old)
    (link : Canonical (readLE old (w 4) 8)) (df : Forward w) (few : d + 4 ≤ cost)
    (mem : t ∈ ts) (small : t.size + 1 ≤ 2 ^ 20) (at_ : t.at_ = b) (names : Names w)
    (w4 : w 4 = r 4 - 272#64)
    (format : readLE old (r 4 - 256#64) 8 = 0xc13ab8#64 ∨
      readLE old (r 4 - 256#64) 8 = 0xc13c28#64)
    (one : readLE old (r 4 - 248#64) 8 = 0xc16ad1#64) (two : readLE old (r 4 - 240#64) 8 = b) :
    Leads p lib ⟨base .named, w, g, old, fs⟩
      (Handed H ⟨base .named, w, g, old, fs⟩ [deep r] fun _ out =>
        (Frozen (user p) old out → Inside p H fs x R (d + 4) ts r m out) ∧
          Copy heap out (r 2) (r 2) 72 ∧ Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64) := by
  have stack := site.stack
  have print := (h.pushed site all push).1.printable site mem small at_
  refine h.tell site cover all push link df few (by rw [w4]; region) (by rw [w4]; region)
    (by rw [w4]; region) .named rfl ⟨names, by rw [w4]; region, ?_, ?_, ?_⟩
  · rwa [w4, show r 4 - 272#64 + 16#64 = r 4 - 256#64 by bv_omega]
  · rwa [w4, show r 4 - 272#64 + 24#64 = r 4 - 248#64 by bv_omega]
  · rwa [w4, show r 4 - 272#64 + 32#64 = r 4 - 240#64 by bv_omega, two]

/-- The last message, with one string. -/
theorem Inside.tellOne (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (push : Changes [deep r] heap old)
    (link : Canonical (readLE old (w 4) 8)) (df : Forward w) (few : d + 4 ≤ cost)
    (mem : t ∈ ts) (small : t.size + 1 ≤ 2 ^ 20) (at_ : t.at_ = b) (names : Names w)
    (w4 : w 4 = r 4 - 272#64) (format : readLE old (r 4 - 256#64) 8 = 0xc36a23#64)
    (one : readLE old (r 4 - 248#64) 8 = b) :
    Leads p lib ⟨base .one, w, g, old, fs⟩
      (Handed H ⟨base .one, w, g, old, fs⟩ [deep r] fun _ out =>
        (Frozen (user p) old out → Inside p H fs x R (d + 4) ts r m out) ∧
          Copy heap out (r 2) (r 2) 72 ∧ Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64) := by
  have stack := site.stack
  have print := (h.pushed site all push).1.printable site mem small at_
  refine h.tell site cover all push link df few (by rw [w4]; region) (by rw [w4]; region)
    (by rw [w4]; region) .one rfl ⟨names, by rw [w4]; region, ?_, ?_⟩
  · rwa [w4, show r 4 - 272#64 + 16#64 = r 4 - 256#64 by bv_omega]
  · rwa [w4, show r 4 - 272#64 + 24#64 = r 4 - 248#64 by bv_omega, one]

/-- A message with two strings. -/
theorem Inside.tellTwo {b' : Word} {s : Text} (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (push : Changes [deep r] heap old)
    (link : Canonical (readLE old (w 4) 8)) (df : Forward w) (few : d + 4 ≤ cost)
    (mem : t ∈ ts) (mem' : s ∈ ts) (small : t.size + 1 ≤ 2 ^ 20) (small' : s.size + 1 ≤ 2 ^ 20)
    (at_ : t.at_ = b) (at' : s.at_ = b') (names : Names w) (w4 : w 4 = r 4 - 272#64)
    (format : readLE old (r 4 - 256#64) 8 = 0xc13b08#64 ∨
      readLE old (r 4 - 256#64) 8 = 0xc13b30#64)
    (one : readLE old (r 4 - 248#64) 8 = b) (two : readLE old (r 4 - 240#64) 8 = b') :
    Leads p lib ⟨base .two, w, g, old, fs⟩
      (Handed H ⟨base .two, w, g, old, fs⟩ [deep r] fun _ out =>
        (Frozen (user p) old out → Inside p H fs x R (d + 4) ts r m out) ∧
          Copy heap out (r 2) (r 2) 72 ∧ Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64) := by
  have stack := site.stack
  have now := (h.pushed site all push).1
  have print := now.printable site mem small at_
  have print' := now.printable site mem' small' at'
  refine h.tell site cover all push link df few (by rw [w4]; region) (by rw [w4]; region)
    (by rw [w4]; region) .two rfl ⟨names, by rw [w4]; region, ?_, ?_, ?_⟩
  · rwa [w4, show r 4 - 272#64 + 16#64 = r 4 - 256#64 by bv_omega]
  · rwa [w4, show r 4 - 272#64 + 24#64 = r 4 - 248#64 by bv_omega, one]
  · rwa [w4, show r 4 - 272#64 + 32#64 = r 4 - 240#64 by bv_omega, two]

/-- A message with the name of the function and two strings. -/
theorem Inside.tellThree {b' : Word} {s : Text} (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (push : Changes [deep r] heap old)
    (link : Canonical (readLE old (w 4) 8)) (df : Forward w) (few : d + 4 ≤ cost)
    (mem : t ∈ ts) (mem' : s ∈ ts) (small : t.size + 1 ≤ 2 ^ 20) (small' : s.size + 1 ≤ 2 ^ 20)
    (at_ : t.at_ = b) (at' : s.at_ = b') (names : Names w) (w4 : w 4 = r 4 - 256#64)
    (format : w 9 = 0xc13ad8#64 ∨ w 9 = 0xc13b58#64)
    (one : readLE old (r 4 - 248#64) 8 = b) (two : readLE old (r 4 - 240#64) 8 = b') :
    Leads p lib ⟨base .three, w, g, old, fs⟩
      (Handed H ⟨base .three, w, g, old, fs⟩ [deep r] fun _ out =>
        (Frozen (user p) old out → Inside p H fs x R (d + 4) ts r m out) ∧
          Copy heap out (r 2) (r 2) 72 ∧ Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64) := by
  have stack := site.stack
  have now := (h.pushed site all push).1
  have print := now.printable site mem small at_
  have print' := now.printable site mem' small' at'
  refine h.tell site cover all push link df few (by rw [w4]; region) (by rw [w4]; region)
    (by rw [w4]; region) .three rfl ⟨names, format, by rw [w4]; region, ?_, ?_⟩
  · rwa [w4, show r 4 - 256#64 + 8#64 = r 4 - 248#64 by bv_omega, one]
  · rwa [w4, show r 4 - 256#64 + 16#64 = r 4 - 240#64 by bv_omega, two]

/-- A call that returns the block of the string at `b`. -/
theorem Inside.drop (h : Inside p H fs x R d (us ++ t :: vs) r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (push : Changes [deep r] heap old)
    (link : Canonical (readLE old (w 4) 8)) (df : Forward w) (at_ : t.at_ = b)
    (w4 : w 4 = r 4 - 240#64) (w7 : w 7 = b) :
    Leads p lib ⟨coreAMD64StringDisposeBase, w, g, old, fs⟩
      (Handed H ⟨coreAMD64StringDisposeBase, w, g, old, fs⟩ (t.blocks ++ [deep r]) fun _ out =>
        (Frozen (user p) old out → Inside p H fs x R d (us ++ vs) r m out) ∧
          Copy heap out (r 2) (r 2) 72 ∧ Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64) := by
  have stack := site.stack
  obtain ⟨h, state, locals⟩ := h.pushed site all push
  have low : w 4 - 4104#64 = r 4 - 4344#64 := by
    rw [w4, BitVec.sub_sub]
    rfl
  have taken := h.texts.step.owned site.stackTaken
  have mem : t ∈ us ++ t :: vs := by simp
  obtain ⟨own, _, gap⟩ := site.slot (at_ ▸ h.slots t mem)
  subst w7
  refine (leads_dispose (n := t.size) (bs := t.blocks) site.host h.frame.code.checks.text
    cover.header.heaps link df (by rw [low]; region) (by rw [w4]; region) own.toShown
    (by rw [low]; exact taken_part taken (by region))
    (gap.mono (by rw [low]; region)) (at_ ▸ h.texts.live t mem)).mono ?_
  rintro s ⟨back, _, step⟩
  have step := step.parts (T := [deep r]) (by rw [low]; simpa using by region)
  exact ⟨back, step.keeps, h.pop site all step,
    copy_trans (h.state site step (h.texts.new t mem) (by simpa using by region)) state,
    copy_trans (h.locals site step (h.texts.new t mem) (by simpa using by region)) locals⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
