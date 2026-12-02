-- The normal form of `Dk A` has 2^k arrows. Agda checks these definitions
-- without normalising them, but Aegle translates the body of a transparent
-- definition to normal form.
module Expensive where

D0 : Set → Set
D0 A = A

D1 : Set → Set
D1 A = D0 A → D0 A

D2 : Set → Set
D2 A = D1 A → D1 A

D3 : Set → Set
D3 A = D2 A → D2 A

D4 : Set → Set
D4 A = D3 A → D3 A

D5 : Set → Set
D5 A = D4 A → D4 A

D6 : Set → Set
D6 A = D5 A → D5 A

D7 : Set → Set
D7 A = D6 A → D6 A

D8 : Set → Set
D8 A = D7 A → D7 A

D9 : Set → Set
D9 A = D8 A → D8 A

D10 : Set → Set
D10 A = D9 A → D9 A

D11 : Set → Set
D11 A = D10 A → D10 A

D12 : Set → Set
D12 A = D11 A → D11 A

D13 : Set → Set
D13 A = D12 A → D12 A

D14 : Set → Set
D14 A = D13 A → D13 A

D15 : Set → Set
D15 A = D14 A → D14 A

D16 : Set → Set
D16 A = D15 A → D15 A

D17 : Set → Set
D17 A = D16 A → D16 A

D18 : Set → Set
D18 A = D17 A → D17 A

D19 : Set → Set
D19 A = D18 A → D18 A

D20 : Set → Set
D20 A = D19 A → D19 A

D21 : Set → Set
D21 A = D20 A → D20 A

D22 : Set → Set
D22 A = D21 A → D21 A

D23 : Set → Set
D23 A = D22 A → D22 A

D24 : Set → Set
D24 A = D23 A → D23 A

D25 : Set → Set
D25 A = D24 A → D24 A

D26 : Set → Set
D26 A = D25 A → D25 A

D27 : Set → Set
D27 A = D26 A → D26 A

D28 : Set → Set
D28 A = D27 A → D27 A

-- Defined after the expensive aliases; translated after their timeouts.
After : Set → Set
After A = A → A
