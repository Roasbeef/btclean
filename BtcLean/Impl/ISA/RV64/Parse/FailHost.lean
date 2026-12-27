import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Parse.FailLibrary
import BtcLean.Impl.ISA.RV64.Parse.Thrown

/-!
  # What Core on RV64 needs to build a read failure

  Besides the library functions a reader uses read-only data of the binary: the
  texts of the failures and two pointers, to the type of the object and to its
  destructor. The loader has set the pointers before the program starts.

  Checked claims:
  * These facts hold after every change of writable bytes.
  * `describe_needs`: a new object can be passed to its constructor.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Chain Wide

/-- The address of the pointer to the type information. -/
abbrev failTypeSlot : Word := 13658720#64

/-- The address of the pointer to the destructor. -/
abbrev failEndSlot : Word := 13652520#64

/-- The addresses of the texts: the end of the data, two texts about a compact
size and two texts about a transaction. -/
def failTexts : List Word := [0x8f69d0, 0x8f7080, 0x8f70a0, 0x8fb1b8, 0x8fb1e0]

/-- The functions, the pointers and the texts for a read failure. -/
structure FailHost (p : Permissions) (H : Heap (Data p)) (lib : Library) (kind : Word)
    (m : Memory) : Prop where
  /-- The functions. -/
  cover : lib.Covers (failLibrary H kind)
  /-- The pointer to the type can be read. -/
  type : Shown p.readable 8 (failTypeSlot, 8)
  /-- It is never written. -/
  typeFixed : Fixed p.writable (failTypeSlot, 8)
  /-- Its value. -/
  typeValue : readLE m failTypeSlot 8 = 13603952#64
  /-- The pointer to the destructor can be read. -/
  finish : Shown p.readable 8 (failEndSlot, 8)
  /-- It is never written. -/
  finishFixed : Fixed p.writable (failEndSlot, 8)
  /-- Its value. -/
  finishValue : readLE m failEndSlot 8 = 8853708#64
  /-- The texts. -/
  texts : ∀ a ∈ failTexts, ∃ n ≤ 1024, TextAt p a n m

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {kind obj a b : Word} {c d n : Nat}
  {m mid heap out : Memory} {r : Nat → Word} {S : List (Word × Nat)}

private theorem slot_keep (fixed : Fixed p.writable (a, 8)) (keep : Frozen p m heap) :
    readLE heap a 8 = readLE m a 8 :=
  read_agree fun x hit => keep x (fixed x hit)

/-- The facts survive changes of writable bytes. -/
theorem FailHost.frozen (h : FailHost p H lib kind m) (keep : Frozen p m heap) :
    FailHost p H lib kind heap :=
  { h with
    typeValue := (slot_keep h.typeFixed keep).trans h.typeValue
    finishValue := (slot_keep h.finishFixed keep).trans h.finishValue
    texts := fun a mem => by
      obtain ⟨n, small, text⟩ := h.texts a mem
      exact ⟨n, small, text.frozen keep⟩ }

/-- A step that keeps all blocks and all requests. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.Since.quiet (h : H.Quiet S m heap) :
    Since H [] S 0 m heap :=
  ⟨h.keeps, fun x own _ => h.taken x own, fun a k _ _ live _ => h.blocks a k live, h.room⟩

/-- A new object can be passed to its constructor. The run started in `m` and
has since changed only its stack `s`, the object and unused bytes. -/
theorem describe_needs {s q : Word × Nat} (host : FailHost p H lib kind out)
    (text : r 11 ∈ failTexts) (one : Since H [] [s] c m mid)
    (grant : H.Grant [q] mid heap 32 (r 10)) (part : Part q s) (two : Since H [] [s] 0 heap out)
    (taken : H.Owned m s.1 s.2) (room : ∃ k, H.room m (k + (c + (failRoom + 1))))
    (low : Part (r 2 - 4096#64, 4096) s) (code : Part (r 12, 16) s)
    (gap : Apart (r 2 - 4096#64, 4096) (r 12, 16)) (shown : Shown p.readable 8 (r 12, 16))
    (number : readLE out (r 12) 4 = 1#64) (value : readLE out (r 12 + 8#64) 8 = kind) :
    FailService.needs H kind ⟨8854808#64, r, out⟩ .describe := by
  have new : Unused H mid (r 10, 32) := unused_grant grant
  have off : Apart (r 10, 32) s := new.apart (one.owned taken)
  have step := one.trans ((Since.grant grant).parts (T := [s]) (by simpa using part)) (by simp)
    (by simpa using .inl .refl)
  have grown := step.owned taken
  obtain ⟨j, all⟩ := two.left (d := failRoom) <| step.left (d := failRoom) <| by
    obtain ⟨j, all⟩ := room
    exact ⟨j, by rwa [show c + units 32 + failRoom = c + (failRoom + 1) by simp [units]; omega]⟩
  have span := grant.span
  exact ⟨⟨⟨grant.aligned, span.1, fun i lt => (span.2 i lt).1⟩, span.1,
      fun i lt => (span.2 i lt).2⟩, two.owned grant.owned, host.texts _ text, shown,
    taken_part (two.owned grown) code, number, value, (off.mono_right low).symm, gap,
    off.mono_right code, j, all⟩

/-- The first call has room, and the stack is in use. -/
theorem leads_failing {pc : Word} {post : State → Prop} (taken : H.Owned m a n)
    (room : ∃ k, H.room m (k + (failRoom + 1))) (changes : Changes [(a, n)] m heap)
    (k : Since H [] [(a, n)] 0 m heap → (∃ k, H.room heap (k + 1)) →
      Leads p lib ⟨pc, r, heap⟩ post) : Leads p lib ⟨pc, r, heap⟩ post := by
  have one := Since.changes changes (List.forall_mem_singleton.mpr taken)
  obtain ⟨j, all⟩ := room
  exact k one ⟨j + failRoom, one.room _ (by rwa [Nat.add_zero, Nat.add_assoc])⟩

/-- Two quiet steps in a row, with stores to the stack behind each. -/
theorem quiet_stores {s q : Word × Nat} {m1 m2 m3 : Memory} (taken : H.Owned m s.1 s.2)
    (one : Changes [s] m m1) (part : Part q s) (quiet : H.Quiet [q] m1 m2)
    (two : Changes [s] m2 m3) : Since H [] [s] 0 m m3 := by
  have first : Since H [] [s] 0 m m1 := .changes one (by simpa using taken)
  have second := first.trans ((Since.quiet quiet).parts (T := [s]) (by simpa using part)) (by simp)
    (by simpa using .inl .refl)
  exact second.trans (.changes two (by simpa using second.owned taken)) (by simp)
    (by simpa using .inl .refl)

/-- The call of the constructor in a run that builds a failure. -/
theorem leads_describing {s q q' : Word × Nat} {m1 m2 m3 : Memory} {text code : Word}
    (host : FailHost p H lib kind out) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (r10 : r 10 = obj)
    (r11 : r 11 = text) (r12 : r 12 = code) (known : text ∈ failTexts)
    (taken : H.Owned m s.1 s.2) (room : ∃ k, H.room m (k + (failRoom + 1)))
    (one : Since H [] [s] 0 m mid) (grant : H.Grant [q] mid m1 32 obj) (part : Part q s)
    (stores : Changes [s] m1 m2) (quiet : H.Quiet [q'] m2 m3) (part' : Part q' s)
    (stores' : Changes [s] m3 out) (low : Part (r 2 - 4096#64, 4096) s) (inside : Part (code, 16) s)
    (gap : Apart (r 2 - 4096#64, 4096) (code, 16)) (shown : Shown p.readable 8 (code, 16))
    (number : readLE out code 4 = 1#64) (value : readLE out (code + 8#64) 8 = kind) :
    Leads p lib ⟨8854808#64, r, out⟩ (Handed H ⟨8854808#64, r, out⟩
      [(r 10, 32), (r 2 - 4096#64, 4096)] fun _ _ => True) := by
  subst r10 r11 r12
  have step := one.trans ((Since.grant grant).parts (T := [s]) (by simpa using part)) (by simp)
    (by simpa using .inl .refl)
  exact leads_describe host.cover link stack (describe_needs host known one grant part
    (quiet_stores (step.owned taken) stores part' quiet stores') taken
    (by simpa only [Nat.zero_add] using room) low inside gap shown number value)

/-- The program is at the entry of `__cxa_throw`. -/
theorem leads_thrown {post : State → Prop} (kind : r 11 = 13603952#64)
    (finish : r 12 = 8853708#64)
    (k : Thrown ⟨8749946#64, r, m⟩ → post ⟨8749946#64, r, m⟩) :
    Leads p lib ⟨8749946#64, r, m⟩ post := .done (k ⟨rfl, kind, finish⟩)

/-- Find the value of a register that was written. -/
macro (name := rvValueTactic) "rv_value" : tactic =>
  `(tactic| (simp only [↓readPut, readKnown] <;> exact rfl))

/-- Build a failure and throw it. The run is behind the last branch in front of
the first call. The first term names the function, then come the facts about
the code and about the failure, then that the stack was in use in an earlier
memory and that this memory had enough room. Since then only the stack has
changed. What remains is the claim about the call of `__cxa_throw`. -/
syntax "rv_fail " term " using " ident ident " from " term ", " term : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rv_fail $name using $code $fail from $taken, $room) => `(tactic|
    (have code' := $code $name
     rv_run code'
     refine leads_failing $taken $room (by region) fun one first => ?_
     rv_heap (leads_allocate (FailHost.cover $fail)) with q1 m2 same1 keeps1 ⟨grant, _⟩
     have code' := $code $name
     rv_run code'
     rv_heap (leads_category (FailHost.cover $fail)) with q2 m3 same2 keeps2 ⟨quiet, kindIs⟩
     have code' := $code $name
     rv_run code'
     refine leads_handed (leads_describing $fail (by rv_side) (by rv_side) (by rv_value)
       (by rv_value) (by rv_value) (by decide) $taken $room one grant (by region) (by region) quiet
       (by region) (by region) (by rv_side) (by region) (by rv_side) (by region)
       (by first | (rv_fact; done) | (rv_fact; decide)) (by rv_fact)) (by assumption) ?_
     intro q3 m4 top kept keeps3 out frozen
     rv_settle kept
     try simp only [↓readPut] at top
     rv_transport frozen
     simp only [↓readPut, readKnown]
     have ⟨_, type, _, typeValue, finish, _, finishValue, _⟩ := $fail
     have code' := $code $name
     rv_run code'
     refine leads_thrown (by rv_fact) (by rv_fact) fun thrown => ?_))

end BtcLean.Impl.ISA.RV64.Parse
