import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.X86.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Saved

/-!
# A function with a frame that asks a coin view many times on x86-64

Between two calls the function knows its frame and the view. The frame is that of the
functions for the signature operations. The function was called with the return address
at the end of its stack, and it reads that address again when it returns.

Checked claims:

* `Viewing.start`: the state after the function has stored its frame.
* `Viewing.access`: the state after a call that may change the view.
* `Viewing.beside`: the state after a call that leaves the view alone.
* `Viewing.below`: the state after stores below the frame.
* `Viewing.site`: the arguments of a call for one coin.
* `Viewing.lookup`: the call of `AccessCoin` and the rest of the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinShown OutPointAt Since Spread Through Watching
  changes_frozen changes_parts taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)}
  {V : CoinView p H} {fs v x : Word}
  {r w : Nat → Word} {coins : UtxoSet} {Q : Word × Nat} {F F' F'' T : List (Word × Nat)}
  {spent k N n total : Nat} {m heap out : Memory} {o : OutPoint}
  {g : Flags} {post : State → Prop}

/-- The frame of the function and the view at `v`. The function uses `N` bytes of stack. -/
structure Viewing (V : CoinView p H) (fs : Word) (r : Nat → Word) (N : Nat) (v : Word)
    (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory) (spent : Nat) (F' : List (Word × Nat))
    (heap : Memory) : Prop
    extends Watching V (r 4 - BitVec.ofNat 64 N, N) v coins F m spent F' heap where
  /-- The stack and the return address were in use at the start. -/
  whole : H.Owned m (r 4 - BitVec.ofNat 64 N) (N + 8)
  /-- They were apart from the view. -/
  offWhole : ∀ f ∈ F, Apart f (r 4 - BitVec.ofNat 64 N, N + 8)
  /-- The frame is a part of them. -/
  frame : Part (r 4 - 64#64, 72) (r 4 - BitVec.ofNat 64 N, N + 8)
  /-- The frame. -/
  saved : InputSaved p fs r m heap

/-- The function has stored its frame. -/
theorem Viewing.start (whole : H.Owned m (r 4 - BitVec.ofNat 64 N) (N + 8))
    (off : ∀ f ∈ F, Apart f (r 4 - BitVec.ofNat 64 N, N + 8))
    (frame : Part (r 4 - 64#64, 72) (r 4 - BitVec.ofNat 64 N, N + 8))
    (view : V.holds v coins F m) (stores : Changes [Q] m heap) (still : Frozen (user p) m heap)
    (part : Part Q (r 4 - BitVec.ofNat 64 N, N)) (saved : InputSaved p fs r m heap) :
    Viewing V fs r N v coins F m 0 F heap where
  toWatching := Watching.start (taken_part whole (Part.head (Nat.le_add_right N 8)))
    (fun f mem => (off f mem).mono_right (Part.head (Nat.le_add_right N 8))) view stores still part
  whole := whole
  offWhole := off
  frame := frame
  saved := saved

/-- The stack is apart from the view. -/
theorem Viewing.away (h : Viewing V fs r N v coins F m spent F' heap) :
    ∀ f ∈ F', Apart f (r 4 - BitVec.ofNat 64 N, N) := h.toWatching.away

/-- The stack is in use. -/
theorem Viewing.mine (h : Viewing V fs r N v coins F m spent F' heap) :
    H.Owned heap (r 4 - BitVec.ofNat 64 N) N := h.toWatching.mine

/-- The frame and the return address keep their bytes during a call. -/
theorem Viewing.copy {R : Memory → Nat → Prop} (h : Viewing V fs r N v coins F m spent F' heap)
    (step : Through H R F' T k heap out) (parts : ∀ q ∈ T, Apart q (r 4 - 64#64, 72)) :
    Copy heap out (r 4 - 64#64) (r 4 - 64#64) 72 :=
  step.copy (taken_part (h.step.owned h.whole h.offWhole) h.frame) fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (h.grown.apart (n := N + 8) h.whole h.offWhole q mem).mono_right h.frame
    · exact parts q mem

/-- A call that may change the view. -/
theorem Viewing.access (h : Viewing V fs r N v coins F m spent F' heap) (host : Host p lib fs)
    (step : Through H (V.room v) F' T k heap out) (same : Frozen (user p) heap out)
    (grown : Spread H heap F' F'') (view : V.holds v coins F'' out)
    (parts : ∀ q ∈ T, Part q (r 4 - BitVec.ofNat 64 N, N) ∧ Apart q (r 4 - 64#64, 72)) :
    Viewing V fs r N v coins F m (spent + k) F'' out where
  toWatching := h.toWatching.access step same grown view fun q mem => (parts q mem).1
  whole := h.whole
  offWhole := h.offWhole
  frame := h.frame
  saved := h.saved.copied host same (h.copy step fun q mem => (parts q mem).2)

/-- A call that leaves the view alone. -/
theorem Viewing.beside (h : Viewing V fs r N v coins F m spent F' heap) (host : Host p lib fs)
    (step : Since H [] T k heap out) (same : Frozen (user p) heap out)
    (parts : ∀ q ∈ T, Part q (r 4 - BitVec.ofNat 64 N, N) ∧ Apart q (r 4 - 64#64, 72)) :
    Viewing V fs r N v coins F m (spent + k) F' out where
  toWatching := h.toWatching.beside step same fun q mem => (parts q mem).1
  whole := h.whole
  offWhole := h.offWhole
  frame := h.frame
  saved := h.saved.copied host same (h.copy step.plain fun q mem => (parts q mem).2)

/-- Stores to the stack below the frame. -/
theorem Viewing.below (h : Viewing V fs r N v coins F m spent F' heap) (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - BitVec.ofNat 64 N, N))
    (stores : Changes [Q] heap out) (part : Part Q (r 4 - BitVec.ofNat 64 N, N))
    (gap : Apart Q (r 4 - 64#64, 72)) : Viewing V fs r N v coins F m spent F' out :=
  h.beside (k := 0) host (Since.changes stores (by simpa using taken_part h.mine part))
    (changes_frozen (p := user p) (changes_parts (qs := [(r 4 - BitVec.ofNat 64 N, N)]) stores
      (by simpa using part)) (by simpa using stack.write))
    (by simpa using ⟨part, gap⟩)

/-- A larger number of requests. -/
theorem Viewing.less (h : Viewing V fs r N v coins F m spent F' heap) (le : spent ≤ k) :
    Viewing V fs r N v coins F m k F' heap := { h with toWatching := h.toWatching.less le }

/-- The arguments of a call for one coin. -/
theorem Viewing.site (h : Viewing V fs r N v coins F m spent F' heap)
    (stack : Owned (reads p) (writes p) 16 (w 4 - BitVec.ofNat 64 n, n))
    (part : Part (w 4 - BitVec.ofNat 64 n, n + 8) (r 4 - BitVec.ofNat 64 N, N))
    (link : Canonical (readLE heap (w 4) 8)) (df : Forward w) (top : Shown (reads p) 8 (w 4, 8))
    (w7 : w 7 = v) (point : OutPointAt (user p) (w 6) o heap)
    (fixed : Fixed (user p).writable (w 6, 36)) (all : ∃ k, V.room v m (k + total))
    (few : spent + V.cost ≤ total) : CoinSite V n w coins F' o heap where
  link := link
  df := df
  stack := stack
  top := top
  taken := taken_part h.mine part
  off f mem := (h.away f mem).mono_right part
  view := w7 ▸ h.view
  point := point
  still := .inl fixed
  room := w7 ▸ h.room all few

/-- The call of `AccessCoin`. The return address is below the two words of local data at
the start of the frame, and the function keeps those two words. -/
theorem Viewing.lookup (h : Viewing V fs r N v coins F m spent F' heap) (host : Host p lib fs)
    (access : AccessesCoins V lib fs m)
    (part : Part (r 4 - 65640#64, 65552) (r 4 - BitVec.ofNat 64 N, N))
    (local_ : Part (r 4 - 80#64, 16) (r 4 - BitVec.ofNat 64 N, N))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 65640#64, 65640))
    (ret : readLE heap (r 4 - 96#64) 8 = x) (link : Canonical x) (df : Forward w)
    (w4 : w 4 = r 4 - 96#64) (w7 : w 7 = v) (point : OutPointAt (user p) (w 6) o heap)
    (fixed : Fixed (user p).writable (w 6, 36)) (all : ∃ k, V.room v m (k + total))
    (few : spent + V.cost ≤ total)
    (k : ∀ q g out F'', q 4 = r 4 - 88#64 → Keeps Wide.saved q w → Forward q →
      Frozen (user p) heap out → Copy heap out (r 4 - 80#64) (r 4 - 80#64) 16 →
      Viewing V fs r N v coins F m (spent + V.cost) F'' out →
      CoinShown (user p) H F'' (q 0) (coins.lookup o) out → Leads p lib ⟨x, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64AccessCoinBase, w, g, heap, fs⟩ post := by
  have low : r 4 - 96#64 - 65544#64 = r 4 - 65640#64 := by rw [BitVec.sub_sub]; rfl
  refine leads_access access h.same (h.site (o := o) (by rw [w4, low]; region)
    (by rw [w4, low]; exact part) (by rwa [w4, ret]) df (by rw [w4]; region) w7 point fixed all few)
      host.keep ?_
  intro q g out F'' top kept df still step grown view shown
  rw [w4, ret]
  rw [w4, w7, low] at step
  rw [w7] at view
  have inside : Part (r 4 - 65640#64, 65544) (r 4 - 65640#64, 65552) := by region
  exact k q g out F'' (by x_fact) kept df still
    (h.toWatching.copy step local_ (by simpa using by region))
    (h.access host step still grown view (by simpa using ⟨inside.trans part, by region⟩)) shown

end BtcLean.Impl.ISA.X86.Chain
